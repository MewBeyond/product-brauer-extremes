import ProductBr.ScaleEvents

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Tilt

/-- Elementary one-sided tilt estimates at an arbitrary finite stage.
The second inequality divides the exponentially reweighted mass into
two discarded tails and one retained interval. -/
structure Bounds (x p : ℝ) (M : ℝ → ℝ) : Prop where
  upper (t : ℝ) (ht : 0 < t) : exp (t*x) * p ≤ M t
  split (s t u R : ℝ) (ht : 0 < t) (hs : s < t) (hu : t < u) :
    M t ≤ exp ((t-s)*x)*M s + exp ((t-u)*R)*M u + exp (t*R)*p

lemma point {s t u : ℝ} (ht : 0 < t) (hs : s < t) (hu : t < u) (x y R : ℝ) :
    exp (t*y) ≤ exp ((t-s)*x)*exp (s*y) + exp ((t-u)*R)*exp (u*y) +
      exp (t*R)*bit (x<y) := by
  rw [← exp_add,← exp_add]
  rcases le_or_gt y x with h|h
  · rw [bit_no (not_lt.mpr h),mul_zero,add_zero]
    exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le
  rw [bit_yes h,mul_one]
  rcases le_or_gt y R with hy|hy
  · exact le_add_of_nonneg_of_le (by positivity) (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy ht.le))
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)) (exp_pos _).le
  nlinarith

theorem bounds {J : Type} {x p : ℝ} {M : ℝ → ℝ} {w f : J → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hp : HasSum (fun j => w j * bit (x < f j)) p)
    (hm : ∀ t : ℝ, HasSum (fun j => w j * exp (t*f j)) (M t)) : Bounds x p M := by
  constructor
  · intro t ht
    refine hasSum_le (fun j => ?_) (hp.mul_left (exp (t*x))) (hm t)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hw j)
    by_cases h : x < f j
    · rw [bit_yes h,mul_one]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ht.le)
    simp [h,(exp_pos _).le]
  intro s t u R ht hs hu
  refine hasSum_le (fun j => ?_) (hm t)
    ((((hm s).mul_left _).add ((hm u).mul_left _)).add (hp.mul_left _))
  exact (mul_le_mul_of_nonneg_left (point ht hs hu x (f j) R) (hw j)).trans (le_of_eq (by ring))

end ProductBr.Tilt
