import ProductBr.TiltLimit

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Tilt

def jump (b : Bool) (a t : ℝ) := t*a*sign b
def transform (b : Bool) (a m z : ℝ) := a*(z - sign b*m)
def shift (L : ℝ → ℝ) (b : Bool) (a m t : ℝ) := L (jump b a t) - jump b a t*m

def Laplace (F : Bool → ℝ → ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ (b : Bool) (a m z : ℝ), 0 < a →
    Bounds (transform b a m z) (F b z) (fun t => exp (shift L b a m t))

lemma Laplace.of_weights {J : Type} {w f : J → ℝ} {L : ℝ → ℝ} {F : Bool → ℝ → ℝ}
    (hw : ∀ j, 0 ≤ w j)
    (hp : ∀ b z, HasSum (fun j => w j * bit (z < sign b * f j)) (F b z))
    (hm : ∀ s, HasSum (fun j => w j * exp (s*f j)) (exp (L s))) : Laplace F L := by
  intro b a m z ha
  refine bounds (w:=w) (f:=fun j => transform b a m (sign b * f j)) hw ?_ ?_
  · exact (hp b z).congr_fun fun j => by simp only [transform,mul_lt_mul_iff_right₀ ha,
      sub_lt_sub_iff_right]
  intro t
  rw [shift,exp_sub,div_eq_mul_inv,← exp_neg]
  refine ((hm (jump b a t)).mul_right (exp (-(jump b a t*m)))).congr_fun ?_
  intro j
  rw [mul_assoc,← exp_add,jump]
  simp only [transform]
  congr 2
  ring

def poissonK (r s : ℝ) := r*(exp s - 1)

theorem poisson_laplace {r : ℝ} (hr : 0 ≤ r) : Laplace (tail r) (poissonK r) :=
  Laplace.of_weights (f:=fun k : ℕ => (k:ℝ)) (Poi.nn hr)
    (fun _ _ => (Poi.restricted hr _).hasSum) (Poi.mgf r)

end ProductBr.Tilt
