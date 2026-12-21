import ProductBr.Product
import Mathlib.LinearAlgebra.Eigenspace.Zero

noncomputable section
open Finset
namespace ProductBr

open scoped Classical

structure Form (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  B : V → V → K
  add : ∀ x y z, B (x+y) z = B x z + B y z
  smul : ∀ (c : K) x y, B (c • x) y = c * B x y
  skew : ∀ x y, B x y = - B y x
  alt : ∀ x, B x x = 0
  perfect : ∀ x, (∀ y, B x y = 0) → x = 0

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Form
variable (J : Form K V)

lemma addR (x y z : V) : J.B x (y+z) = J.B x y + J.B x z := by
  rw [J.skew,J.add,J.skew y x,J.skew z x]; ring

lemma smulR (c : K) (x y : V) : J.B x (c • y) = c * J.B x y := by
  rw [J.skew,J.smul,J.skew y x]; ring

@[simp] lemma zero (x : V) : J.B 0 x = 0 := by
  simpa only [zero_smul,zero_mul] using J.smul 0 x x

@[simp] lemma zeroR (x : V) : J.B x 0 = 0 := by rw [J.skew,J.zero,neg_zero]

lemma sub (x y z : V) : J.B (x-y) z = J.B x z - J.B y z := by
  rw [sub_eq_add_neg,J.add,← neg_one_smul K y,J.smul]; ring

lemma subR (x y z : V) : J.B x (y-z) = J.B x y - J.B x z := by
  rw [J.skew,J.sub,J.skew y x,J.skew z x]; ring

/-- The multiplier is part of the type. -/
structure Sim (μ : K) where
  e : V ≃ₗ[K] V
  sim : ∀ x y, J.B (e x) (e y) = μ * J.B x y

variable {J} {μ : K}

lemma Sim.ext {a b : Sim J μ} (h : ∀ x, a.e x = b.e x) : a = b := by
  cases a; cases b; congr; exact LinearEquiv.ext h

instance simFinite [Fintype V] : Fintype (Sim J μ) :=
  Fintype.ofInjective (fun a => fun x => a.e x) (fun _ _ h => Sim.ext (congrFun h))

instance spHasId : Nonempty (Sim J 1) :=
  ⟨⟨LinearEquiv.refl K V,fun _ _ => (one_mul _).symm⟩⟩

def Sim.post (a : Sim J μ) (h : Sim J 1) : Sim J μ where
  e := a.e.trans h.e
  sim x y := by rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,h.sim,one_mul,a.sim]

def Sim.inverse (h : Sim J 1) : Sim J 1 where
  e := h.e.symm
  sim x y := by simpa using (h.sim (h.e.symm x) (h.e.symm y)).symm

def shift (h : Sim J 1) : Sim J μ ≃ Sim J μ where
  toFun a := a.post h
  invFun a := a.post h.inverse
  left_inv a := Sim.ext fun x => h.e.symm_apply_apply (a.e x)
  right_inv a := Sim.ext fun x => h.e.apply_symm_apply (a.e x)

def twist (a : Sim J μ) (h : Sim J 1) : Sim J μ where
  e := (h.e.symm.trans a.e).trans h.e
  sim x y := by
    simp only [LinearEquiv.trans_apply,h.sim,a.sim,one_mul]
    exact congrArg (μ * ·) (show J.B (h.e.symm x) (h.e.symm y) = J.B x y by
      simpa using (h.sim (h.e.symm x) (h.e.symm y)).symm)

def relative (a b : Sim J μ) (hμ : μ ≠ 0) : Sim J 1 where
  e := a.e.trans b.e.symm
  sim x y := by
    rw [one_mul]
    apply mul_left_cancel₀ hμ
    rw [← b.sim,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,a.sim]

def torsor (b : Sim J μ) (hμ : μ ≠ 0) : Sim J μ ≃ Sim J 1 where
  toFun a := relative a b hμ
  invFun a := ⟨a.e.trans b.e,fun x y => by
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,b.sim,a.sim,one_mul]⟩
  left_inv a := Sim.ext fun x => b.e.apply_symm_apply (a.e x)
  right_inv a := Sim.ext fun x => b.e.symm_apply_apply (a.e x)

/-- Witt extension for the given ambient form. Only existence of a transporter
is used, including for subspaces with degenerate induced forms. -/
def Witt (B : Form K V) : Prop :=
  ∀ {U : Type} [AddCommGroup U] [Module K U] (f g : U →ₗ[K] V),
    Function.Injective f → Function.Injective g →
    (∀ x y, B.B (f x) (f y) = B.B (g x) (g y)) →
    ∃ h : Sim B 1, ∀ x, h.e (f x) = g x

end Form

end ProductBr
