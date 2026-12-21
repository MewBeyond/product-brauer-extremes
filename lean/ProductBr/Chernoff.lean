import ProductBr.Cubic

noncomputable section
open Real Finset
namespace ProductBr

namespace Poi

lemma exp_markov {r a s : ℝ} (hr : 0 ≤ r) (A : ℕ → Prop)
    (ha : ∀ k, A k → a ≤ s*k) :
    pr r A ≤ exp (r*(exp s-1) - a) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _)]
  refine hasSum_le ?_ ((restricted hr A).hasSum.mul_right (exp a)) (mgf r s)
  intro k
  by_cases h : A k
  · rw [bit_yes h,mul_one]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (ha k h)) (nn hr k)
  rw [bit_no h,mul_zero,zero_mul]
  exact mul_nonneg (nn hr k) (exp_pos _).le

lemma chernoff {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (A : ℕ → Prop)
    (ha : ∀ n, A n → log c * (c*r) ≤ log c * n) :
    pr r A ≤ exp (-r * rate c) := by
  refine (exp_markov hr A ha).trans_eq ?_
  rw [exp_log hc,rate]
  congr 1
  ring

end Poi

namespace Normal

def prob (b : Bool) (t x : ℝ) := Poi.pr (t^2) (fun n => x < loc b t n)

lemma prob_eq (b : Bool) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    prob b t x = tail (t^2) b (sign b*t^2 + x*t) := by
  unfold prob tail
  congr 1; funext n; apply propext
  rw [loc,lt_div_iff₀ ht]
  constructor <;> intro <;> linarith

theorem far (b : Bool) {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (hyt : y < t) :
    prob b t y ≤ exp (-t^2 * rate (point b t y)) := by
  have hp : 0 < point b t y := by
    rw [point,← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ ht]
    cases b <;> norm_num [sign] <;> linarith
  have he : point b t y * t^2 = t^2 + sign b*y*t := by
    rw [point]; field_simp
  apply Poi.chernoff (sq_nonneg _) hp
  intro n hn
  rw [loc,lt_div_iff₀ ht] at hn
  rw [he]
  cases b with
  | true =>
    have hl : 1 ≤ point true t y := le_add_of_nonneg_right (by norm_num [sign]; positivity)
    exact mul_le_mul_of_nonneg_left (by norm_num [sign] at *; linarith) (log_nonneg hl)
  | false =>
    have hl : point false t y ≤ 1 := by
      rw [point]
      simp only [sign,Bool.false_eq_true,if_false,neg_mul,one_mul,neg_div]
      linarith [div_nonneg hy ht.le]
    exact mul_le_mul_of_nonpos_left (by norm_num [sign] at *; linarith)
      (log_nonpos hp.le hl)

end Normal

end ProductBr
