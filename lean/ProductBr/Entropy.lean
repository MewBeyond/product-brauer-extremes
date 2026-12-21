import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Real Finset
namespace ProductBr

def rate (x : ℝ) : ℝ := 1 - x + x*log x

@[simp] lemma rate_zero : rate 0 = 1 := by simp [rate]
@[simp] lemma rate_one : rate 1 = 0 := by simp [rate]

lemma log_plain {x : ℝ} (h : |x| ≤ 1/2) : |log (1+x)| ≤ 2*|x| := by
  have hx := abs_log_sub_add_sum_range_le
    (show |-x| < 1 from by rw [abs_neg]; linarith) 0
  simp only [sub_neg_eq_add,abs_neg,sum_range_zero,zero_add,pow_one] at hx
  refine hx.trans ((div_le_iff₀ (by linarith : 0 < 1-|x|)).mpr ?_)
  nlinarith [abs_nonneg x]

lemma log_cubic {x : ℝ} (h : |x| ≤ 1/2) :
    |log (1+x) - (x-x^2/2+x^3/3)| ≤ 2*x^4 := by
  have hx := abs_log_sub_add_sum_range_le
    (show |-x| < 1 from by rw [abs_neg]; linarith) 3
  norm_num [sum_range_succ,abs_neg] at hx
  convert le_trans hx _ using 1
  · congr 1; ring
  apply (div_le_iff₀ (by linarith : 0 < 1-|x|)).mpr
  rw [show |x|^4 = x^4 from Even.pow_abs (by decide : Even 4) _]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ x^4 by positivity)]

theorem entropy_cubic {x : ℝ} (hx : |x| ≤ 1/2) :
    |rate (1+x) - (x^2/2-x^3/6)| ≤ 4*x^4 := by
  have ht : |1+x| ≤ 3/2 := (abs_add_le 1 x).trans (by rw [abs_one]; linarith)
  rw [show rate (1+x) - (x^2/2-x^3/6) =
    (1+x)*(log (1+x) - (x-x^2/2+x^3/3)) + x^4/3 by unfold rate; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ x^4/3)]
  exact (add_le_add (mul_le_mul ht (log_cubic hx) (abs_nonneg _) (by norm_num)) le_rfl).trans
    (by linarith [show 0 ≤ x^4 by positivity])

lemma rate_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt rate (log x) x := by
  convert ((hasDerivAt_id' x).const_sub 1).add
    ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).log hx.ne')) using 1
  field_simp
  ring

end ProductBr
