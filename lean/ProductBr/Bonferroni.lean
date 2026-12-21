import ProductBr.Law
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
open Finset
namespace ProductBr

open scoped Classical

/-- Inclusion-exclusion through the requested order, including term zero. -/
def alternating (k n : ℕ) : ℝ := ∑ h ∈ range (k+1), (-1 : ℝ)^h * n.choose h

lemma alt_succ (k n : ℕ) : alternating (k+1) n =
    alternating k n + (-1 : ℝ)^(k+1) * n.choose (k+1) :=
  sum_range_succ _ _

lemma alt_closed (k n : ℕ) :
    alternating k (n+1) = (-1 : ℝ)^k * n.choose k := by
  induction k with
  | zero => simp [alternating]
  | succ k ih =>
    rw [alt_succ,ih,Nat.choose_succ_succ,pow_succ]
    push_cast
    ring

lemma alt_none (k : ℕ) : alternating k 0 = 1 := by
  rw [alternating,sum_range_succ']
  simp

lemma bon_even (h n : ℕ) : bit (n = 0) ≤ alternating (2*h) n := by
  cases n with
  | zero => simp [alt_none]
  | succ n =>
    rw [alt_closed,pow_mul]
    simp

lemma bon_odd (h n : ℕ) : alternating (2*h+1) n ≤ bit (n = 0) := by
  cases n with
  | zero => simp [alt_none]
  | succ n =>
    rw [alt_closed,pow_succ,pow_mul]
    simp

lemma bon_gap (h n : ℕ) (hp : 0 < h) :
    alternating (2*h) n - alternating (2*h-1) n = n.choose (2*h) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [show 2*(a+1) = (2*a+1)+1 by omega,alt_succ,Nat.add_sub_cancel]
  rw [show (-1:ℝ)^(2*a+1+1) = 1 by rw [show 2*a+1+1 = 2*(a+1) by omega,pow_mul]; simp]
  ring

lemma bon_loss (h n : ℕ) (hp : 0 < h) :
    alternating (2*h) n - bit (n = 0) ≤ n.choose (2*h) := by
  rw [← bon_gap h n hp]
  apply sub_le_sub_left
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [show 2*(a+1)-1 = 2*a+1 by omega]
  exact bon_odd a n

lemma active_choose {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] (k : ℕ) :
    ((s.filter p).card.choose k : ℝ) =
      ∑ t ∈ powersetCard k s, bit (∀ i ∈ t, p i) := by
  rw [sum_bit,← card_powersetCard]
  congr 2
  ext t
  simp only [mem_filter,mem_powersetCard,subset_iff,mem_filter]
  grind

lemma actives_zero {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (s.filter p).card = 0 ↔ ∀ i ∈ s, ¬ p i := by
  simp [card_eq_zero,filter_eq_empty_iff]

end ProductBr
