import ProductBr.Law
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Finset Real
namespace ProductBr.Poi

open scoped Classical

variable {r : ℝ} {A B : ℕ → Prop}

def mass (r : ℝ) (k : ℕ) : ℝ := exp (-r) * (r^k / k.factorial)

def pr (r : ℝ) (A : ℕ → Prop) := ∑' k, mass r k * bit (A k)

@[simp] lemma zero (r : ℝ) : mass r 0 = exp (-r) := by simp [mass]

@[simp] lemma one (r : ℝ) : mass r 1 = exp (-r)*r := by simp [mass]

lemma nn (hr : 0 ≤ r) (k : ℕ) : 0 ≤ mass r k := by unfold mass; positivity

lemma pos (hr : 0 < r) (k : ℕ) : 0 < mass r k := by unfold mass; positivity

theorem series (r : ℝ) : HasSum (fun n : ℕ => r^n / n.factorial) (exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ r

theorem total (r : ℝ) : HasSum (mass r) 1 := by
  simpa only [mass,← exp_add,neg_add_cancel,exp_zero] using (series r).mul_left (exp (-r))

theorem mgf (r s : ℝ) :
    HasSum (fun k => mass r k * exp (s*k)) (exp (r*(exp s-1))) := by
  rw [show r*(exp s-1) = -r+r*exp s by ring,exp_add]
  convert (series (r*exp s)).mul_left (exp (-r)) using 1
  funext k
  rw [mass,mul_comm s,exp_nat_mul,mul_pow]
  ring

lemma restricted (hr : 0 ≤ r) (A : ℕ → Prop) :
    Summable (fun k => mass r k * bit (A k)) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (nn hr k) (bit_nn _))
    (fun k => mul_le_of_le_one_right (nn hr k) (bit_le _)) (total r).summable

lemma pr_nn (hr : 0 ≤ r) (A : ℕ → Prop) : 0 ≤ pr r A :=
  tsum_nonneg fun k => mul_nonneg (nn hr k) (bit_nn _)

lemma pr_le (hr : 0 ≤ r) (A : ℕ → Prop) : pr r A ≤ 1 := by
  rw [← (total r).tsum_eq]
  exact (restricted hr A).tsum_le_tsum
    (fun k => mul_le_of_le_one_right (nn hr k) (bit_le _)) (total r).summable

lemma mono (hr : 0 ≤ r) (h : ∀ k, A k → B k) : pr r A ≤ pr r B :=
  (restricted hr A).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (bit_mono (h k)) (nn hr k)) (restricted hr B)

lemma comp (hr : 0 ≤ r) (A : ℕ → Prop) : pr r (fun k => ¬A k) = 1 - pr r A := by
  simp only [pr,bit_not,mul_sub,mul_one]
  rw [(total r).summable.tsum_sub (restricted hr A),(total r).tsum_eq]

lemma atom (r : ℝ) (j : ℕ) : pr r (· = j) = mass r j := by
  unfold pr
  rw [tsum_eq_single j (fun k hk => by simp [hk])]
  simp

lemma sum_le (hr : 0 ≤ r) (s : Finset ℕ) (A : ℕ → Prop) :
    ∑ i ∈ s, mass r i * bit (A i) ≤ pr r A :=
  (restricted hr A).sum_le_tsum s (fun i _ => mul_nonneg (nn hr i) (bit_nn _))

lemma union (hr : 0 ≤ r) (A B : ℕ → Prop) :
    pr r (fun k => A k ∨ B k) ≤ pr r A + pr r B := by
  unfold pr
  rw [← (restricted hr A).tsum_add (restricted hr B)]
  exact (restricted hr _).tsum_le_tsum
    (fun k => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (bit_or_le _ _) (nn hr k))
    ((restricted hr _).add (restricted hr _))

end ProductBr.Poi
