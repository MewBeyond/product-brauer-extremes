import ProductBr.Poisson
import ProductBr.ProductBounds

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Falling

def coef (d j : ℕ) := (-1:ℝ)^j / ((d.factorial:ℝ)*j.factorial)
def probe (h d n : ℕ) := (n.choose d:ℝ) * alternating h (n-d)
def approxMass (h d : ℕ) (v : ℝ) := ∑ j ∈ range (h+1), coef d j * v^(d+j)

lemma exact_bit (n d : ℕ) : (n.choose d:ℝ)*bit (n-d = 0) = bit (n=d) := by
  rcases lt_trichotomy n d with h|h|h
  · simp [Nat.choose_eq_zero_of_lt h,h.ne]
  · simp [h]
  simp [h.ne',Nat.ne_of_gt (Nat.sub_pos_of_lt h)]

theorem upper (h d n : ℕ) : bit (n=d) ≤ probe (2*h) d n :=
  (exact_bit n d).symm.le.trans (mul_le_mul_of_nonneg_left (bon_even _ _) (by positivity))

theorem lower (h d n : ℕ) : probe (2*h+1) d n ≤ bit (n=d) :=
  (mul_le_mul_of_nonneg_left (bon_odd _ _) (Nat.cast_nonneg (n.choose d))).trans
    (exact_bit _ _).le

lemma desc (d j n : ℕ) :
    (n.descFactorial (d+j) : ℝ) =
    ((d.factorial:ℝ)*j.factorial)*n.choose d*(n-d).choose j := by
  have h := Nat.descFactorial_mul_descFactorial (n:=n) (Nat.le_add_right d j)
  rw [Nat.add_sub_cancel_left] at h
  rw [← h,Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

lemma expand (h d n : ℕ) :
    probe h d n = ∑ j ∈ range (h+1), coef d j * n.descFactorial (d+j) := by
  rw [probe,alternating,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [desc,coef]
  field_simp

lemma approx_limit (d : ℕ) (v : ℝ) :
    Tendsto (fun h => approxMass h d v) atTop (𝓝 (Poi.mass v d)) := by
  have h := ((Poi.series (-v)).tendsto_sum_nat.mul_const (v^d/d.factorial)).comp
    (tendsto_add_atTop_nat 1)
  refine h.congr fun k => ?_
  rw [Function.comp_apply,approxMass,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [coef,neg_pow,pow_add]
  ring

end ProductBr.Falling
