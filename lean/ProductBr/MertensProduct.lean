import ProductBr.PrimeSquares

noncomputable section
open Finset Real
namespace ProductBr.Mertens

def average (s : Finset ℕ) := ∑ t ∈ s.powerset, mass t * log (den t)

lemma den_pos {s : Finset ℕ} (hp : ∀ p ∈ s, Nat.Prime p) : 0 < den s :=
  prod_pos fun p h => (hp p h).pos

lemma average_insert {s : Finset ℕ} {p : ℕ} (h : p ∉ s) (hp : Nat.Prime p)
    (hs : ∀ q ∈ s, Nat.Prime q) :
    average (insert p s) = (1+(p:ℝ)⁻¹)*average s +
      (log p / p)*product s := by
  have ep : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [average,sum_powerset_insert h]
  have H : ∀ t ∈ s.powerset, mass (insert p t) * log (den (insert p t)) =
      (p:ℝ)⁻¹ * (mass t * log (den t)) + (log p / p) * mass t := by
    intro t ht
    have hn := mem_powerset.mp ht
    have et : 0 < (den t : ℝ) := by exact_mod_cast den_pos (fun q hq => hs q (hn hq))
    have e : den (insert p t) = p * den t := prod_insert (fun hx => h (hn hx))
    unfold mass
    rw [e,Nat.cast_mul,Real.log_mul ep.ne' et.ne',mul_inv_rev, div_eq_mul_inv]
    ring
  rw [sum_congr rfl H,sum_add_distrib,← mul_sum,← mul_sum,← expand]
  unfold average
  ring

lemma average_bound (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q) :
    average s ≤ (∑ p ∈ s, log p / p)*product s := by
  induction s using Finset.induction with
  | empty => simp [average,den]
  | @insert p s h ih =>
    have h0 : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    rw [average_insert h (hs p (mem_insert_self _ _)) h0,sum_insert h]
    have e : product (insert p s) = (1+(p:ℝ)⁻¹)*product s := prod_insert h
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left (ih h0) (show 0 ≤ 1+(p:ℝ)⁻¹ by positivity)
    have h2 : 0 ≤ (log p/p)*(p:ℝ)⁻¹*product s := mul_nonneg
      (mul_nonneg (div_nonneg (log_natCast_nonneg _) (by positivity)) (by positivity))
      (product_pos _).le
    linarith

lemma small_mass (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q) (n : ℕ) :
    (∑ t ∈ s.powerset with den t ≤ n, mass t) ≤ harmonic n := by
  let b := s.powerset.filter (fun t => den t ≤ n)
  have hh : ∀ t ∈ b, ∀ q ∈ t, Nat.Prime q :=
    fun _ ht q hq => hs q (mem_powerset.mp (mem_filter.mp ht).1 hq)
  have hin : Set.InjOn den (b : Set (Finset ℕ)) := by
    intro t ht u hu h
    have et : (den t).primeFactors = t := Nat.primeFactors_prod (hh t ht)
    have eu : (den u).primeFactors = u := Nat.primeFactors_prod (hh u hu)
    exact et.symm.trans ((congrArg Nat.primeFactors h).trans eu)
  have h : b.image den ⊆ Icc 1 n := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨den_pos (hh t ht),(mem_filter.mp ht).2⟩
  rw [harmonic_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity))
  rw [sum_image hin]
  exact le_rfl

lemma product_bound (s : Finset ℕ) {Y : ℝ} (hy : 1 ≤ Y)
    (h : ∀ p ∈ s, Nat.Prime p ∧ log p ≤ Y) :
    product s ≤ 10*Y := by
  have hy0 : 0 < Y := by linarith
  let n := ⌊exp Y⌋₊
  have hn : 0 < n := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hy0.le)
  have h0 : ∀ p ∈ s, Nat.Prime p := fun p hp => (h p hp).1
  have h1 : ∀ p ∈ s, Nat.Prime p ∧ p ≤ n := by
    intro p hp
    have hp' := h p hp
    have pp : (0 : ℝ) < p := by exact_mod_cast hp'.1.pos
    exact ⟨hp'.1,Nat.le_floor ((log_le_iff_le_exp pp).mp hp'.2)⟩
  have hu : log n ≤ Y :=
    (log_le_iff_le_exp (by positivity : (0:ℝ) < n)).mpr (Nat.floor_le (exp_pos _).le)
  have hA : average s ≤ 2 * Y * product s := (average_bound s h0).trans
    (mul_le_mul_of_nonneg_right ((prime_log_sum _ _ hn h1).trans
      (by linarith)) (product_pos _).le)
  let m := ⌊exp (4*Y)⌋₊
  have hm : 0 < m := Nat.le_floor (by simp; linarith)
  have hsmall : (∑ t ∈ s.powerset with den t ≤ m, mass t) ≤ 5*Y := by
    have ev : log m ≤ 4*Y := (log_le_iff_le_exp (by positivity : (0:ℝ) < m)).mpr
      (Nat.floor_le (exp_pos _).le)
    exact (small_mass s h0 m).trans ((harmonic_le_one_add_log m).trans (by linarith))
  have ht : (4*Y)*(∑ t ∈ s.powerset with ¬den t ≤ m, mass t) ≤ average s := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun t => ¬ den t ≤ m) s.powerset)
      (f := fun t => mass t * log (den t)) (fun t _ _ =>
      mul_nonneg (mass_nn _) (log_natCast_nonneg _)))
    apply sum_le_sum
    intro t hh
    have he := (Nat.floor_lt (exp_pos (4*Y)).le).mp (lt_of_not_ge (mem_filter.mp hh).2)
    have hl : 4*Y ≤ log (den t) := (lt_log_iff_exp_lt ((exp_pos _).trans he)).mpr he |>.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hl (mass_nn _)
  have hsplit := sum_filter_add_sum_filter_not s.powerset (fun t => den t ≤ m) mass
  rw [← expand] at hsplit
  apply le_of_mul_le_mul_left _ hy0
  nlinarith only [ht,hA,mul_le_mul_of_nonneg_left hsmall hy0.le,
    congrArg (Y * ·) hsplit]

end ProductBr.Mertens
