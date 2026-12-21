import ProductBr.Law

noncomputable section
open Finset
namespace ProductBr.Quadratic

open scoped Classical
variable {K : Type} [Field K] [Fintype K]

def count (μ t : K) : ℝ := ∑ a : K, bit (a*(t-a) = μ)

lemma unique_bit {X : Type} [Fintype X] (a : X) (p : X → Prop)
    (h : ∀ x, p x ↔ x = a) : (∑ x, bit (p x)) = 1 := by
  simp [h,bit]

lemma horizontal {μ : K} (hμ : μ ≠ 0) (a : K) :
    (∑ t : K, bit (a*(t-a) = μ)) = 1 - bit (a = 0) := by
  by_cases h : a = 0
  · subst a; simp [Ne.symm hμ]
  rw [bit_no h,sub_zero]
  refine unique_bit (μ/a+a) _ ?_
  intro t
  rw [mul_comm,← eq_div_iff h,sub_eq_iff_eq_add]

theorem total {μ : K} (hμ : μ ≠ 0) :
    (∑ t : K, count μ t) = Fintype.card K - (1:ℝ) := by
  unfold count
  rw [sum_comm]
  simp_rw [horizontal hμ]
  simp [sum_sub_distrib,bit]

lemma bc_one (b z : K) :
    (∑ c : K, bit (b*c = z)) =
    1 - bit (b = 0) + bit (b = 0) * (Fintype.card K * bit (z = 0)) := by
  by_cases h : b = 0
  · subst b; simp [eq_comm (a := z)]
  rw [bit_no h,sub_zero,zero_mul,add_zero]
  refine unique_bit (z/b) _ ?_
  intro c; rw [mul_comm,eq_div_iff h]

lemma bc (z : K) :
    (∑ b : K, ∑ c : K, bit (b*c = z)) =
      (Fintype.card K:ℝ)-1 + Fintype.card K * bit (z = 0) := by
  simp_rw [bc_one]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul]
  simp [bit]

lemma matrices (μ t : K) :
    (∑ a : K, ∑ b : K, ∑ c : K, bit (b*c = a*(t-a)-μ)) =
      (Fintype.card K:ℝ) * (Fintype.card K - 1 + count μ t) := by
  simp_rw [bc,sub_eq_zero]
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_add]
  rfl

lemma all_matrices {μ : K} (hμ : μ ≠ 0) :
    (∑ t : K, ∑ a : K, ∑ b : K, ∑ c : K, bit (b*c = a*(t-a)-μ)) =
      (Fintype.card K:ℝ) * ((Fintype.card K:ℝ)^2-1) := by
  simp_rw [matrices]
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,total hμ]
  ring

end ProductBr.Quadratic
