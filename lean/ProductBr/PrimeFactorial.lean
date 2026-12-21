import ProductBr.PrimeList

noncomputable section
open Finset Real
namespace ProductBr

lemma log_factorization (n : ℕ) (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p) = log n := by
  have h := Nat.factorization_prod_pow_eq_self hn
  rw [Finsupp.prod,Nat.support_factorization] at h
  have e : ∏ p ∈ n.primeFactors, (p:ℝ) ^ n.factorization p = n := by
    exact_mod_cast h
  have nz : ∀ p ∈ n.primeFactors, (p:ℝ)^n.factorization p ≠ 0 := by
    intro p hp
    have h0 := (Nat.mem_primeFactors.mp hp).1.pos
    positivity
  rw [← e,log_prod _ _ nz]
  simp only [log_pow]

lemma div_factorial (n p : ℕ) (hp : Nat.Prime p) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n+2 by omega)]
  have h := single_le_sum (f := fun i => n / p^i)
    (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p n+2) by simp)
  simpa using h

lemma floor_factorial (n p : ℕ) (hp : Nat.Prime p) (h : p ≤ n) :
    (n : ℝ) * (log p / p) ≤ 2 * ((n.factorial.factorization p : ℝ) * log p) := by
  have h0 := hp.pos
  have ht := Nat.div_add_mod n p
  have hr := Nat.mod_lt n h0
  have hn := Nat.mul_le_mul_left p ((Nat.one_le_div_iff h0).mpr h)
  have he : n ≤ 2 * n.factorial.factorization p * p := by
    have hh := Nat.mul_le_mul_left p (div_factorial n p hp)
    nlinarith
  have hex : (n:ℝ) ≤ 2 * (n.factorial.factorization p : ℝ) * p := by exact_mod_cast he
  have hl := log_natCast_nonneg p
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hex hl]

lemma prime_log_sum (s : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ n) :
    (∑ p ∈ s, log p / p) ≤ 2 * log n := by
  have sub : s ⊆ n.factorial.primeFactors := by
    intro p hp
    obtain ⟨pr,le⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr
      ⟨pr,Nat.dvd_factorial pr.pos le,(Nat.factorial_pos n).ne'⟩
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  calc
    _ ≤ ∑ p ∈ s, 2 * ((n.factorial.factorization p : ℝ) * log p) := by
      rw [mul_sum]
      exact sum_le_sum fun p hp => floor_factorial n p (hs p hp).1 (hs p hp).2
    _ ≤ ∑ p ∈ n.factorial.primeFactors, 2 * ((n.factorial.factorization p : ℝ) * log p) :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ =>
        mul_nonneg (by norm_num) (mul_nonneg (by positivity) (log_natCast_nonneg p)))
    _ = 2 * log n.factorial := by
      rw [← mul_sum,log_factorization _ (Nat.factorial_pos n).ne']
    _ ≤ _ := by
      have he := Real.log_le_log (show 0 < (n.factorial:ℝ) by positivity)
        (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
      rw [log_pow] at he
      linarith

namespace PrimeList
variable {ι : Type} (P : PrimeList ι)

lemma weighted {R : ℝ} (hr : 0 ≤ R) (s : Finset ι) (hs : ∀ i ∈ s, P.cost i ≤ R) :
    (∑ i ∈ s, P.cost i / P.norm i) ≤ 2 * R := by
  let n := ⌊exp R⌋₊
  have h1 : (1:ℝ) ≤ exp R := Real.one_le_exp_iff.mpr hr
  have hn : 0 < n := Nat.le_floor (by simpa using h1)
  have h : ∀ p ∈ s.image P.p, Nat.Prime p ∧ p ≤ n := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨P.prime i,Nat.le_floor ((log_le_iff_le_exp (P.pos i)).mp (hs i hi))⟩
  have e := prime_log_sum _ _ hn h
  rw [sum_image P.inj.injOn] at e
  exact e.trans (mul_le_mul_of_nonneg_left
    ((log_le_iff_le_exp (show 0 < (n:ℝ) by positivity)).mpr
      (Nat.floor_le (exp_pos R).le)) (by norm_num))

lemma block_rate {R C : ℝ} (hr : 0 < R) (hc : 0 ≤ C) (s : Finset ι)
    (hs : ∀ i ∈ s, R/2 < P.cost i ∧ P.cost i ≤ R) (g : ι → ℝ)
    (hg : ∀ i, g i ≤ C / P.norm i) :
    (∑ i ∈ s, g i) ≤ 4*C := by
  apply le_of_mul_le_mul_left _ (show 0 < R/2 by positivity)
  calc
    _ ≤ C * ∑ i ∈ s, P.cost i / P.norm i := by
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun i hi => ?_
      refine (mul_le_mul_of_nonneg_left (hg i) (by positivity : 0 ≤ R/2)).trans ?_
      rw [← mul_div_assoc,← mul_div_assoc,mul_comm (R/2)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hs i hi).1.le hc) (P.pos i).le
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (P.weighted hr.le s (fun i hi => (hs i hi).2)) hc
      linarith

end PrimeList

end ProductBr
