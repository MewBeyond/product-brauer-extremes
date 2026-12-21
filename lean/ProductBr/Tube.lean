import ProductBr.StirlingTail
import ProductBr.SumTail

noncomputable section
open Real
namespace ProductBr.Normal

/-- Auxiliary window for a standardized threshold x and standard deviation t. -/
structure Tube (p t x : ℝ) : Prop where
  hp : 8 ≤ p
  ht : p^8 ≤ t
  low : -1 ≤ x
  high : x ≤ p^3

variable {p t x z : ℝ}

namespace Tube

variable (H : Tube p t x)
include H

lemma pos : 0 < p := by linarith [H.hp]
lemma one : 1 ≤ p := by linarith [H.hp]
lemma pow (n : ℕ) (hn : 1 ≤ n) : p ≤ p^n :=
  by simpa using pow_le_pow_right₀ H.one hn

lemma scale : p ≤ t := (H.pow 8 (by decide)).trans H.ht
lemma std : 0 < t := H.pos.trans_le H.scale
lemma small : 1/t ≤ 1 := one_div_le_one_div_of_le zero_lt_one (H.one.trans H.scale) |>.trans (by simp)

lemma center : |x| ≤ p^3 := abs_le.mpr
  ⟨by linarith [H.low,H.pow 3 (by decide),H.one],H.high⟩

lemma fourth : p^3 * 4 ≤ t := by
  refine le_trans ?_ H.ht
  rw [show p^8 = p^3*p^5 by ring]
  have := H.pos
  exact mul_le_mul_of_nonneg_left (by linarith [H.pow 5 (by decide),H.hp]) (by positivity)

lemma bounds : -t ≤ x ∧ x ≤ x+p ∧ x+p < t ∧ 0 ≤ x+p := by
  have := H.fourth
  have := H.hp
  have := H.pow 3 (by decide)
  exact ⟨by linarith [H.low,H.scale],by linarith,by linarith [H.high],by linarith [H.low]⟩

lemma band_size (hz : x ≤ z) (hy : z ≤ x+p) : |z| ≤ 2 * p^3 := by
  rw [abs_le]
  constructor <;> linarith [H.low,H.hp,H.high,H.pow 3 (by decide)]

lemma local_size (hz : x ≤ z) (hy : z ≤ x+p) : |z|/t ≤ 1/2 := by
  rw [div_le_iff₀ H.std]
  linarith [H.fourth,H.band_size hz hy]

lemma cubic_diff (hz : x ≤ z) (hy : z ≤ x+p) :
    |z^3-x^3| ≤ 12*p^7 := by
  have hp := H.pos
  have ha := H.band_size hz hy
  have hb : |x| ≤ 2*p^3 := H.center.trans (by linarith [H.pow 3 (by decide)])
  have hc : |z-x| ≤ p := by rw [abs_of_nonneg (sub_nonneg.mpr hz)]; linarith
  rw [show z^3-x^3 = (z-x)*(z^2+z*x+x^2) by ring,abs_mul]
  have ht : |z^2+z*x+x^2| ≤ (2*p^3)^2 + (2*p^3)*(2*p^3) + (2*p^3)^2 := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_pow,abs_mul]; gcongr
    rw [abs_pow]; gcongr
  exact (mul_le_mul hc ht (abs_nonneg _) hp.le).trans_eq (by ring)

end Tube

end ProductBr.Normal
