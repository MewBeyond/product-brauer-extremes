import Mathlib.Algebra.BigOperators.Field
import ProductBr.Joint
import ProductBr.Kubilius

noncomputable section
open Finset
namespace ProductBr.Joint

open scoped Classical

variable {Ω : Type} [Fintype Ω] (P D : Law Ω)

def common (x : Ω) := min (P.w x) (D.w x)
def excess (x : Ω) := P.w x - common P D x
def defect := 1 - ∑ x, common P D x

lemma excess_nn (x : Ω) : 0 ≤ excess P D x := sub_nonneg.mpr (min_le_left _ _)
lemma excess_sum : ∑ x, excess P D x = defect P D := by
  simp only [excess,sum_sub_distrib,P.total,defect]

lemma excess_le (x : Ω) : excess P D x ≤ defect P D := by
  rw [← excess_sum]
  exact single_le_sum (fun i _ => excess_nn P D i) (mem_univ x)

lemma defect_nn : 0 ≤ defect P D := by
  rw [← excess_sum]
  exact sum_nonneg fun x _ => excess_nn P D x

lemma swap_common (x : Ω) : common D P x = common P D x := min_comm _ _
lemma swap_defect : defect D P = defect P D := by simp only [defect,swap_common P D]

def weight (x y : Ω) :=
  (if x = y then common P D x else 0) + excess P D x * excess D P y / defect P D

lemma symmetric (x y : Ω) : weight D P y x = weight P D x y := by
  simp only [weight,swap_common P D,swap_defect P D]
  by_cases h : x = y <;> simp [h,Ne.symm,mul_comm]

lemma weight_nn (x y : Ω) : 0 ≤ weight P D x y := by
  refine add_nonneg ?_ (div_nonneg
    (mul_nonneg (excess_nn _ _ _) (excess_nn _ _ _)) (defect_nn _ _))
  split
  · exact le_min (P.nn _) (D.nn _)
  exact le_rfl

lemma weight_sum (x : Ω) : ∑ y, weight P D x y = P.w x := by
  simp only [weight,sum_add_distrib,← sum_div,← mul_sum,excess_sum,swap_defect P D]
  rw [sum_ite_eq,if_pos (mem_univ _)]
  by_cases he : defect P D = 0
  · have h0 := le_antisymm ((excess_le _ _ x).trans_eq he) (excess_nn P D x)
    rw [h0,zero_mul,zero_div,add_zero]
    exact (sub_eq_zero.mp h0).symm
  rw [mul_div_cancel_right₀ _ he,excess,add_sub_cancel]

def maximal : Joint P D :=
  ofWeights P D (weight P D) (weight_nn P D) (weight_sum P D)
    fun y => by simp_rw [symmetric D P]; exact weight_sum _ _ _

lemma diagonal (x : Ω) : (maximal P D).dist.w (x,x) = common P D x := by
  change weight P D x x = _
  have hz : excess P D x * excess D P x = 0 := by
    rcases le_total (P.w x) (D.w x) with h|h
    · simp [excess,common,min_eq_left h]
    simp [excess,common,min_eq_left h]
  simp [weight,hz]

lemma matching (J : Joint P D) (f : Ω → ℝ) :
    J.dist.E (fun z => f z.2 * bit (z.1 = z.2)) =
      ∑ i, J.dist.w (i,i) * f i := by
  simp [Law.E,Fintype.sum_prod_type,bit]

lemma mismatch (J : Joint P D) :
    J.dist.pr (fun z => z.1 ≠ z.2) = 1 - ∑ i, J.dist.w (i,i) := by
  rw [Law.pr_not,Law.pr]
  simpa only [one_mul,mul_one] using congrArg (fun x => 1-x) (matching P D J (fun _ => 1))

theorem optimal (J : Joint P D) :
    defect P D ≤ J.dist.pr (fun z => z.1 ≠ z.2) := by
  rw [mismatch,defect]
  refine sub_le_sub_left (sum_le_sum fun i _ => le_min ?_ ?_) _
  · rw [← J.rows]
    exact single_le_sum (f:=fun j => J.dist.w (i,j)) (fun _ _ => J.dist.nn _) (mem_univ i)
  rw [← J.cols]
  exact single_le_sum (f:=fun j => J.dist.w (j,i)) (fun _ _ => J.dist.nn _) (mem_univ i)

theorem attained : (maximal P D).dist.pr (fun z => z.1 ≠ z.2) = defect P D := by
  simp only [mismatch,diagonal,defect]

theorem from_variation {r : ℝ} (h : Variation P D r) :
    (maximal P D).dist.pr (fun z => z.1 ≠ z.2) ≤ r := by
  rw [attained,← excess_sum]
  let A := fun i => D.w i ≤ P.w i
  have he : ∀ i, excess P D i = P.w i * bit (A i) - D.w i * bit (A i) := by
    intro i
    by_cases hi : D.w i ≤ P.w i
    · simp [excess,common,A,hi]
    simp [excess,common,min_eq_left (le_of_not_ge hi),A,hi]
  simp_rw [he]
  rw [sum_sub_distrib]
  exact (_root_.abs_le.mp (h A)).2

end ProductBr.Joint
