import ProductBr.NormalRange

noncomputable section
open Real Filter Topology
namespace ProductBr.Moderate

/-- The largest scale of the squared corrected normal levels used here. -/
def span (t : ℝ) : ℝ := t ^ (1/3:ℝ) * (log t) ^ (2/3:ℝ)

lemma sixth_eq {t : ℝ} (h : 0 < t) : sixth t = t ^ (1/6:ℝ) := by
  rw [sixth,rpow_def_of_pos h,mul_one_div]

lemma third_eq {t : ℝ} (h : 0 < t) : sixth t ^ 2 = t ^ (1/3:ℝ) := by
  rw [sixth,rpow_def_of_pos h,← exp_nat_mul]
  congr 1
  push_cast
  ring

lemma width_eq {t : ℝ} (h : 1 < t) : width t ^ 2 = span t := by
  have ht := zero_lt_one.trans h
  rw [width,mesh,div_pow,Real.sq_sqrt ht.le,← exp_nat_mul,span,rpow_def_of_pos ht,
    rpow_def_of_pos (log_pos h)]
  conv => lhs; lhs; rw [← exp_log ht]
  rw [← exp_sub,← exp_add]
  congr 1
  push_cast
  ring

lemma width_root {t : ℝ} (h : 1 < t) : width t = √(span t) := by
  rw [← width_eq h,sqrt_sq]
  exact div_nonneg (sqrt_nonneg _) (exp_pos _).le

end ProductBr.Moderate
