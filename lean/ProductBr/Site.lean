import ProductBr.Reduction
import ProductBr.Regular
import ProductBr.Complement

noncomputable section
open Finset
namespace ProductBr

/-- A prime used for geometric monodromy. -/
def goodPrime (p Q : ℕ) : Prop := Nat.Prime p ∧ 7 ≤ p ∧ ¬ p ∣ Q

/-- The local coordinate choices and the root compatibility of the
reduced characteristic polynomial. W is the plane complement. -/
structure Site {A V : Type} [CommRing A] {Ω : V → Type} {g : V → ℕ}
    (T : ∀ v, Ω v → Fin (g v) → A) (Q p : ℕ) where
  K : Type
  [fieldK : Field K]
  [finiteK : Fintype K]
  [primeK : CharP K p]
  [oddK : NeZero (2:K)]
  size : Fintype.card K = p
  L : Type
  [fieldL : Field L]
  [primeL : CharP L p]
  emb : K →+* L
  red : A →+* L
  W : V → Type
  [groupW : ∀ v, AddCommGroup (W v)]
  [spaceW : ∀ v, Module K (W v)]
  [finiteW : ∀ v, Fintype (W v)]
  form : ∀ v, Form K (W v)
  dim (v : V) : Module.finrank K ((K × K) × W v) = 2 * g v
  matrix : ∀ v, Ω v → (form v).plusPlane.Sim (Q:K)
  reduction (v : V) (a : Ω v) :
    Form.Realizes (matrix v a) emb (fun i => red (T v a i))

attribute [instance] Site.fieldK Site.finiteK Site.primeK Site.oddK
  Site.fieldL Site.primeL Site.groupW Site.spaceW Site.finiteW

namespace Site

variable {A V : Type} [CommRing A] {Ω : V → Type} {g : V → ℕ}
  {T : ∀ v, Ω v → Fin (g v) → A} {Q p : ℕ} (Z : Site T Q p)

abbrev draw (v : V) := (Z.form v).plusPlane.Sim (Q:Z.K)

def ideal (v : V) : Z.draw v → Profile Z.K := Form.profile

def realData (v : V) (x : Ω v) : Profile Z.K := Z.ideal v (Z.matrix v x)

instance full (v : V) [Nonempty (Ω v)] : Nonempty (Z.draw v) :=
  Nonempty.map (Z.matrix v) inferInstance

theorem multiplier (hp : goodPrime p Q) : (Q:Z.K) ≠ 0 :=
  mt (CharP.cast_eq_zero_iff Z.K p _).mp hp.2.2

variable [∀ v, Nonempty (Ω v)]

def dist (v : V) := Law.uniform (Z.draw v)

theorem regular (hp : goodPrime p Q) {d : ℕ} (hd : 1 ≤ d)
    (hg : ∀ v, 2 * g v ≤ d) (v : V) :
    Profile.Regular (Z.dist v) (Z.ideal v) p d := by
  have hq : 3 ≤ (Fintype.card Z.K:ℝ) := by
    rw [Z.size]
    exact_mod_cast (show 3 ≤ p from le_trans (by decide) hp.2.1)
  have hdim := Nat.cast_le (α:=ℝ) |>.mpr ((Z.dim v).trans_le (hg _))
  letI : Nonempty ((Z.form v).Sim (Q:Z.K)) :=
    Form.complement (Z.multiplier hp) (Classical.choice (Z.full v))
  simpa only [Z.size] using Form.regular (Z.form v).extend (Z.form v).plusPlane.extend
    (Z.multiplier hp) hq (by exact_mod_cast hd : (1:ℝ) ≤ d) hdim

end Site

end ProductBr
