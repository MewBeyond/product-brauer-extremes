import ProductBr.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Real Filter Topology
namespace ProductBr

theorem continuous_rate : Continuous rate :=
  (continuous_const.sub continuous_id).add continuous_mul_log

lemma rate_slope {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    ∃ c ∈ Set.Ioo x y, log c = (rate y - rate x)/(y-x) :=
  exists_hasDerivAt_eq_slope rate log h continuous_rate.continuousOn
    fun _ ht => rate_deriv (hx.trans_lt ht.1)

lemma rising {x y : ℝ} (hx : 1 ≤ x) (h : x < y) : rate x < rate y := by
  obtain ⟨c,hc,he⟩ := rate_slope (zero_le_one.trans hx) h
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp
    ((log_pos (hx.trans_lt hc.1)).trans_eq he))

lemma falling {x y : ℝ} (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1) : rate y < rate x := by
  obtain ⟨c,hc,he⟩ := rate_slope hx h
  have hh := he.symm.trans_lt (log_neg (hx.trans_lt hc.1) (hc.2.trans_le hy))
  exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr h)).mp hh)

theorem upper_root {s : ℝ} (hs : 0 < s) :
    ∃ c : ℝ, 1 < c ∧ rate c = s := by
  let y := exp (s+2)
  have hy : 1 ≤ y := one_le_exp (by linarith)
  have he : s ≤ rate y := by
    rw [rate,show log y = s+2 from log_exp _]
    nlinarith [show 1 ≤ y from hy]
  obtain ⟨c,hc,h⟩ := intermediate_value_Icc hy continuous_rate.continuousOn
    (show s ∈ Set.Icc (rate 1) (rate y) from ⟨rate_one.le.trans hs.le,he⟩)
  exact ⟨c,lt_of_le_of_ne hc.1 (fun he => by rw [← he,rate_one] at h; linarith),h⟩

theorem lower_root {s : ℝ} (hs : 0 < s) (h1 : s < 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ rate c = s := by
  obtain ⟨c,hc,h⟩ := intermediate_value_Icc' zero_le_one continuous_rate.continuousOn
    (show s ∈ Set.Icc (rate 1) (rate 0) from by simp [hs.le,h1.le])
  exact ⟨c,lt_of_le_of_ne hc.1 (fun he => by rw [← he,rate_zero] at h; linarith),
    lt_of_le_of_ne hc.2 (fun he => by rw [he,rate_one] at h; linarith),h⟩

end ProductBr
