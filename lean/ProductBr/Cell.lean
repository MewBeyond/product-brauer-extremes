import ProductBr.Cubic
import ProductBr.LogTail

noncomputable section
open Real Finset
namespace ProductBr.Normal

def cell (t z : ℝ) := bar (z-1/t) - bar z

lemma cell_point {t : ℝ} (ht : 0 < t) (z : ℝ) :
    ∃ w : ℝ, z - 1/t ≤ w ∧ w ≤ z ∧ cell t z = phi w / t := by
  obtain ⟨w,hw,he⟩ := segment bar_deriv (z-1/t) z
  rcases hw with ⟨h1,h2⟩|⟨h1,h2⟩
  · refine ⟨w,h1,h2,?_⟩
    unfold cell
    rw [sub_sub_cancel] at he
    linarith [show -phi w * (1/t) = -(phi w/t) by ring]
  linarith [show 0 < 1/t by positivity]

lemma cell_pos {t : ℝ} (ht : 0 < t) (z : ℝ) : 0 < cell t z := by
  obtain ⟨w,_,_,he⟩ := cell_point ht z
  rw [he]
  exact div_pos (phi_pos w) ht

lemma cell_log {t : ℝ} (ht : 0 < t) (z : ℝ) :
    |log (cell t z) - log (phi z/t)| ≤ (|z|+1/t)/t := by
  obtain ⟨w,h1,h2,he⟩ := cell_point ht z
  rw [he,log_div (phi_pos _).ne' ht.ne',log_div (phi_pos _).ne' ht.ne',phi_log,phi_log,
    show -w^2/2 - log normC - log t - (-z^2/2-log normC-log t) = (z+w)/2*(z-w) by ring,
    abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sub_nonneg.mpr h2)]
  rw [show (|z|+1/t)/t = (|z|+1/t)*(1/t) by ring]
  exact mul_le_mul (by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),abs_le]
    constructor <;> linarith [le_abs_self z,neg_le_abs z,show 0 ≤ 1/t by positivity])
      (by linarith) (by linarith) (by positivity)

theorem lattice_log (b : Bool) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (hz : |loc b t n|/t ≤ 1/2) (x : ℝ) :
    let z := loc b t n
    |log (Poi.mass (t^2) n) - log (cell t z) - cube b t x| ≤
      4*|z|^4/t^2 + |z|/t + |z^3-x^3|/(6*t) + |drift n| + (|z|+1/t)/t := by
  intro z
  rw [show log (Poi.mass (t^2) n) - log (cell t z) - cube b t x =
    (log (Poi.mass (t^2) n) - (log (phi z/t)+cube b t x)) -
      (log (cell t z) - log (phi z/t)) by ring]
  exact (abs_sub _ _).trans (add_le_add (local_log b ht n hz x) (cell_log ht z))

end ProductBr.Normal
