import ProductBr.Transvections
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Determinant

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

lemma iterate (f : V →ₗ[K] V) (h : ∀ x, f (f x - x) = f x - x) (n : ℕ) (x : V) :
    (f^n) x = x + (n:K) • (f x - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply,ih,map_add,map_smul,h,Nat.cast_succ,add_smul,one_smul]
    abel

variable [Fintype K]

theorem unipotent (f : V →ₗ[K] V) (h : ∀ x, f (f x - x) = f x - x) :
    LinearMap.det f = 1 := by
  obtain ⟨p,hp,_,hp',-⟩ := FiniteField.card' K
  letI : Fact (Nat.Prime p) := ⟨hp'⟩
  have e : f^p = 1 := by
    ext x
    rw [iterate f h,CharP.cast_eq_zero K p,zero_smul,add_zero]
    rfl
  apply frobenius_inj K p
  rw [frobenius_def,← map_pow,e,map_one,map_one]

variable (J : Form K V)

lemma det_shear (u : V) (c : K) :
    LinearMap.det (J.transvection u c).e.toLinearMap = 1 := by
  apply unipotent (J.shear u c)
  intro x
  rw [J.shear_apply,J.shear_apply,add_sub_cancel_left,J.smulR,J.alt,mul_zero,mul_zero,
    zero_smul,add_zero]

lemma direct_special {x y : V} (h : J.B y x ≠ 0) :
    ∃ k : J.Sim 1, LinearMap.det k.e.toLinearMap = 1 ∧ k.e x = y ∧
      ∀ z, J.B x z = J.B y z → k.e z = z := by
  refine ⟨J.transvection (y-x) (J.B y x)⁻¹,J.det_shear _ _,?_,?_⟩
  · change x + ((J.B y x)⁻¹ * J.B (y-x) x) • (y-x) = y
    rw [J.sub,J.alt,sub_zero,inv_mul_cancel₀ h,one_smul,add_sub_cancel]
  intro z hz
  change z + ((J.B y x)⁻¹ * J.B (y-x) z) • (y-x) = z
  rw [J.sub,hz,sub_self,mul_zero,zero_smul,add_zero]

end ProductBr.Form
