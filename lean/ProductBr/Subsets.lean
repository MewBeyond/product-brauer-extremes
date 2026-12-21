import ProductBr.Bonferroni

noncomputable section
open Finset
namespace ProductBr

variable {ι : Type}

lemma first_two_powers {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^(n+1) + (n+1 : ℝ) * y * x^n ≤ (x+y)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [pow_succ (x+y) (n+1)]
    refine le_trans ?_ h
    push_cast
    rw [pow_succ x (n+1),pow_succ x n]
    nlinarith only [show 0 ≤ (n+1:ℝ)*y^2*x^n by positivity]

def symmetric (s : Finset ι) (p : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ powersetCard k s, ∏ i ∈ t, p i

lemma symmetric_step [DecidableEq ι] (s : Finset ι) (p : ι → ℝ) (k : ℕ)
    (i : ι) (hi : i ∉ s) :
    symmetric (insert i s) p (k+1) = symmetric s p (k+1) + p i * symmetric s p k := by
  have hall : ∀ {k : ℕ} {t : Finset ι}, t ∈ powersetCard k s → i ∉ t :=
    fun {_ _} ht h => hi ((mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (powersetCard (k+1) s) ((powersetCard k s).image (insert i)) := by
    refine disjoint_left.mpr ?_
    intro t ht ht'
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht'
    exact hall ht (mem_insert_self i x)
  unfold symmetric
  rw [powersetCard_succ_insert hi,sum_union hd,sum_image,mul_sum]
  · congr 1
    exact sum_congr rfl fun t ht => prod_insert (hall ht)
  intro x hx y hy h
  simpa [erase_insert (hall hx),erase_insert (hall hy)] using
    congrArg (fun z : Finset ι => z.erase i) h

lemma symmetric_bound (s : Finset ι) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (k : ℕ) :
    k.factorial * symmetric s p k ≤ (∑ i ∈ s, p i)^k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    cases k with
    | zero => simp [symmetric]
    | succ k =>
      have hh : powersetCard (k+1) (∅ : Finset ι) = ∅ := by
        rw [← card_eq_zero,card_powersetCard,card_empty,Nat.choose_eq_zero_of_lt (by omega)]
      simp [symmetric,hh]
  | @insert i s hi ih =>
    cases k with
    | zero => simp [symmetric]
    | succ k =>
      rw [symmetric_step s p k i hi,sum_insert hi,add_comm (p i)]
      apply le_trans _ (first_two_powers (sum_nonneg (fun j _ => hp j)) (hp i) k)
      rw [mul_add]
      apply add_le_add (ih (k+1))
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      convert mul_le_mul_of_nonneg_left (ih k)
        (mul_nonneg (show (0 : ℝ) ≤ k+1 by positivity) (hp i)) using 1
      ring

end ProductBr
