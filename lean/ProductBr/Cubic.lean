import ProductBr.Tails
import ProductBr.Stirling

noncomputable section
open Real
namespace ProductBr.Normal

def loc (b : Bool) (t : ℝ) (n : ℕ) := sign b * (n - t^2)/t
def cube (b : Bool) (t x : ℝ) := sign b * x^3/(6*t)
def point (b : Bool) (t z : ℝ) := 1+sign b*z/t

lemma twice_sign (b : Bool) (x : ℝ) : sign b*(sign b*x) = x := by
  rw [← mul_assoc,← sq,sign_square,one_mul]

lemma translate (b : Bool) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    point b t (loc b t n) = n/t^2 := by
  rw [point,loc,← mul_div_assoc,twice_sign]
  field_simp
  ring

lemma cube_diff (b : Bool) {t : ℝ} (ht : 0 < t) (x z : ℝ) :
    |cube b t z - cube b t x| = |z^3 - x^3|/(6*t) := by
  rw [cube,cube,← sub_div,← mul_sub,abs_div,abs_mul,abs_sign,one_mul,
    abs_of_pos (show (0:ℝ) < 6*t by positivity)]

lemma displacement (b : Bool) {t : ℝ} (ht : 0 < t) (z : ℝ) :
    |sign b*z/t| = |z|/t := by rw [abs_div,abs_mul,abs_sign,one_mul,abs_of_pos ht]

lemma deviation (b : Bool) {t z : ℝ} (ht : 0 < t) (hz : |z|/t ≤ 1/2) :
    |-(t^2) * rate (point b t z) - (-z^2/2 + cube b t z)| ≤ 4*|z|^4/t^2 := by
  let w := sign b*z/t
  have hw : |w| ≤ 1/2 := by unfold w; rwa [displacement _ ht]
  have he : -z^2/2 + cube b t z = -t^2*(w^2/2-w^3/6) := by
    unfold w cube
    cases b <;> simp only [sign,if_true,if_false,Bool.false_eq_true] <;> field_simp <;> ring
  rw [he,← mul_sub,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (entropy_cubic hw) (sq_nonneg t)).trans_eq ?_
  have h4 := Even.pow_abs (by decide : Even 4) w
  rw [← h4,displacement b ht z]
  field_simp

lemma central_index (b : Bool) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (hz : |loc b t n|/t ≤ 1/2) : t^2/2 ≤ n := by
  have hr := (abs_le.mp (show |sign b*loc b t n/t| ≤ 1/2 by
    rwa [displacement b ht])).1
  have h1 := translate b ht n
  unfold point at h1
  have h2 : 1/2 ≤ n/t^2 := by linarith
  linarith [(le_div_iff₀ (by positivity : 0 < t^2)).mp h2]

lemma log_prefactor (b : Bool) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (hn : 0 < n) (hz : |loc b t n|/t ≤ 1/2) :
    |log t - log n/2| ≤ |loc b t n|/t := by
  have h := log_plain (show |sign b*loc b t n/t| ≤ 1/2 by rwa [displacement b ht])
  rw [← point,translate b ht,log_div (by positivity) (by positivity),log_pow,
    displacement b ht,Nat.cast_ofNat] at h
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

theorem local_log (b : Bool) {t : ℝ} (ht : 0 < t) (n : ℕ)
    (hz : |loc b t n|/t ≤ 1/2) (x : ℝ) :
    let z := loc b t n
    |log (Poi.mass (t^2) n) - (log (phi z / t)+cube b t x)| ≤
      4*|z|^4/t^2 + |z|/t + |z^3-x^3|/(6*t) + |drift n| := by
  have hn : 0 < n := by
    exact_mod_cast (show (0:ℝ)<t^2/2 by positivity).trans_le (central_index b ht n hz)
  intro z
  have h1 := deviation b ht hz
  rw [translate b ht] at h1
  have h2 := log_prefactor b ht n hn hz
  have h3 := cube_diff b ht x z
  rw [stirling_mass (by positivity) hn,log_div (phi_pos _).ne' ht.ne',phi_log,abs_le]
  unfold z at *
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,
      (abs_le.mp h2).1,(abs_le.mp h2).2,(abs_le.mp h3.le).1,(abs_le.mp h3.le).2,
      neg_le_abs (drift n),le_abs_self (drift n)]

end ProductBr.Normal
