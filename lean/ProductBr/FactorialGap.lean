import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ProductBr.IndependentBlocks

noncomputable section
open Finset Real
namespace ProductBr.Block

lemma half_factorial (k : ℕ) : k^k ≤ (2*k).factorial := by
  rw [two_mul,← Nat.factorial_mul_ascFactorial]
  have h := Nat.pow_succ_le_ascFactorial (k+1) k
  exact (Nat.pow_le_pow_left (Nat.le_succ k) k).trans
    (h.trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)))

lemma half_series {s : Finset ℕ} : (∑ j ∈ s, (1/2 : ℝ)^j) ≤ 2 := by
  have h : ∀ n : ℕ, (∑ j ∈ range n, (1/2:ℝ)^j) = 2 - 2*(1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  let n := s.sup id + 1
  have hs : s ⊆ range n := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)).trans ?_
  rw [h]
  exact sub_le_self _ (by positivity)

def loss (u j : ℕ) : ℝ := exp (-(u*log u)/2) * (1/2:ℝ)^j

lemma loss_nn (u j : ℕ) : 0 ≤ loss u j := by unfold loss; positivity

lemma loss_sum (s : Finset ℕ) (u : ℕ) :
    (∑ j ∈ s, loss u j) ≤ 2 * exp (-(u*log u)/2) := by
  unfold loss
  rw [← mul_sum,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left half_series (exp_pos _).le

lemma loss_exp (s : Finset ℕ) (u : ℕ) :
    (∑ j ∈ s, loss u j) * exp (∑ j ∈ s, loss u j) ≤
      2 * exp 2 * exp (-(u*log u)/2) := by
  have h := loss_sum s u
  have hu := mul_nonneg (Nat.cast_nonneg (α := ℝ) u) (log_natCast_nonneg u)
  have h1 := exp_le_one_iff.mpr (show -(u*log u)/2 ≤ 0 by linarith)
  rw [mul_right_comm]
  exact mul_le_mul h (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)

lemma loss_ge_power {u : ℕ} (hu : 4 ≤ (u:ℝ)) (j : ℕ) :
    (1 / √(u:ℝ))^(u+j) ≤ loss u j := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hs : 2 ≤ √(u:ℝ) := (le_sqrt (by norm_num) hu0.le).mpr (by linarith)
  have he : (1 / √(u:ℝ))^u = exp (-(u*log u)/2) := by
    rw [show -(u*log u)/2 = u * (-(log u / 2)) by ring,exp_nat_mul,exp_neg,exp_half,
      exp_log hu0,one_div]
  rw [pow_add,he]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hs) _) (exp_pos _).le

lemma factorial_gap {u j : ℕ} {C : ℝ} (hu : 4 ≤ (u:ℝ)) (hc : 0 ≤ C)
    (h : exp (2*C) * C^2 ≤ √(u:ℝ)) :
    C^(2*(u+j)) / (2*(u+j)).factorial ≤ loss u j * exp (-(2*C)) := by
  let k := u+j
  have hu0 : (0:ℝ) < u := by linarith
  have hk : (u:ℝ) ≤ k := by exact_mod_cast Nat.le_add_right _ _
  have hk0 : 0 < k := by exact_mod_cast hu0.trans_le hk
  have hk' : 1 ≤ (k:ℝ) := by linarith
  have hpow : exp (2*C) ≤ (exp (2*C))^k :=
    le_self_pow₀ (Real.one_le_exp_iff.mpr (by positivity)) hk0.ne'
  have hroot : √(u:ℝ) ≤ (k:ℝ)/√(u:ℝ) := by
    rw [le_div_iff₀ (by positivity),Real.mul_self_sqrt hu0.le]
    exact hk
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  change C^(2*k) / (2*k).factorial * _ ≤ _
  rw [pow_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (C^2)^k * exp (2*C)^k := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ ((1/√(u:ℝ))*k)^k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [mul_comm (C^2),one_div,inv_mul_eq_div]
      exact h.trans hroot
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul (loss_ge_power hu j) (by exact_mod_cast half_factorial k)
        (by positivity) (loss_nn _ _)

end ProductBr.Block
