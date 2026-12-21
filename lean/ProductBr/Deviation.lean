import ProductBr.Coordinates

noncomputable section
open Finset
namespace ProductBr.Law

open scoped Classical

variable {Ω ι : Type} [Fintype Ω] (P : Law Ω)

/-- Centered second moment. -/
def variance (f : Ω → ℝ) : ℝ := P.E fun x => (f x - P.E f)^2

lemma variance_nn (f : Ω → ℝ) : 0 ≤ P.variance f := P.nonneg (fun _ => sq_nonneg _)

lemma variance_eq (f : Ω → ℝ) :
    P.variance f = P.E (fun x => f x ^ 2) - P.E f ^ 2 := by
  simp only [variance,sub_sq,P.sub,P.add,P.mulR,P.mul,P.const]
  ring

lemma var_bit (A : Ω → Prop) :
    P.variance (fun x => bit (A x)) ≤ P.pr A := by
  rw [P.variance_eq]
  simp only [bit_sq,pr]
  exact sub_le_self _ (sq_nonneg _)

lemma markov {f : Ω → ℝ} {p : Ω → Prop} {b : ℝ} (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, p x → b ≤ f x) : b * P.pr p ≤ P.E f := by
  rw [pr,← P.mul]
  apply P.mono
  intro x
  by_cases hx : p x
  · simpa [hx] using h x hx
  simpa [hx] using hf x

lemma chebyshev (f : Ω → ℝ) (a t : ℝ) (ht : 0 ≤ t) :
    t^2 * P.pr (fun x => t ≤ |f x - a|) ≤ P.E fun x => (f x - a)^2 := by
  refine P.markov (fun _ => sq_nonneg _) ?_
  intro x hx
  exact (sq_le_sq.mpr (by rwa [abs_of_nonneg ht]))

lemma failure (f : Ω → ℝ) (hf : 0 ≤ P.E f) :
    (P.E f)^2 * P.pr (fun x => f x ≤ P.E f / 2) ≤ 4 * P.variance f := by
  have h := P.chebyshev f (P.E f) (P.E f/2) (by positivity)
  have h' := P.pr_mono (A := fun x => f x ≤ P.E f / 2)
    (B := fun x => P.E f / 2 ≤ |f x - P.E f|) (fun x hx =>
      (le_abs.mpr (Or.inr (by linarith))))
  unfold variance
  nlinarith only [h,mul_le_mul_of_nonneg_left h' (sq_nonneg (P.E f))]

lemma cov_sum (s : Finset ι) (f : ι → Ω → ℝ) :
    P.variance (fun x => ∑ i ∈ s, f i x) =
    ∑ i ∈ s, ∑ j ∈ s, (P.E (fun x => f i x * f j x) - P.E (f i) * P.E (f j)) := by
  rw [variance_eq,P.sum s f]
  simp only [sq,sum_mul_sum,sum_sub_distrib]
  rw [P.sum s (fun i x => ∑ j ∈ s, f i x * f j x)]
  exact congrArg (· - _) (sum_congr rfl fun i _ =>
    P.sum s (fun j x => f i x * f j x))

lemma var_additive (s : Finset ι) (f : ι → Ω → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      P.E (fun x => f i x * f j x) = P.E (f i) * P.E (f j)) :
    P.variance (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.variance (f i) := by
  rw [P.cov_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi,P.variance_eq]
  · simp [sq]
  intro j hj hji
  rw [h i hi j hj (Ne.symm hji),sub_self]

lemma abs_diff {f g : Ω → ℝ} {b : ℝ} (h : ∀ x, |f x - g x| ≤ b) :
    |P.E f - P.E g| ≤ b := by
  rw [← P.sub]
  exact (P.abs_le _).trans (P.upper h)

lemma difference {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    0 ≤ P.E g - P.E f := sub_nonneg.mpr (P.mono h)

end ProductBr.Law
