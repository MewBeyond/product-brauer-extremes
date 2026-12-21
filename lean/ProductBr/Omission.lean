import ProductBr.Mertens
import ProductBr.Law

noncomputable section
open Finset Real
namespace ProductBr.PrimeList

variable {ι : Type} [Fintype ι] (P : PrimeList ι)

lemma log_primes (B : ℕ) (hb : 0 < B) :
    ∑ p ∈ B.primeFactors, log p ≤ log B := by
  have h : ∀ p ∈ B.primeFactors, 0 < (p:ℝ) := by
    intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  rw [← log_prod _ (fun p : ℕ => (p : ℝ)) (fun p hp => (h p hp).ne')]
  refine log_le_log (prod_pos h) ?_
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd B)

lemma large_drop {B : ℕ} (hb : 0 < B) {Y : ℝ} (hy : 0 < Y) :
    ((B.primeFactors.filter (fun p : ℕ => Y < log p)).card:ℝ) ≤ log B/Y := by
  let s := B.primeFactors.filter (fun p : ℕ => Y < log p)
  rw [le_div_iff₀ hy]
  calc
    _ = ∑ _ ∈ s, Y := by simp [s]
    _ ≤ ∑ p ∈ s, log p := sum_le_sum fun _ hp => (mem_filter.mp hp).2.le
    _ ≤ ∑ p ∈ B.primeFactors, log p := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
      exact fun _ hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)
    _ ≤ _ := log_primes _ hb

theorem omission {F B : ℕ} {Y : ℝ} (hall : P.Covers F Y) (hY : 0 < Y) (hb : 0 < B)
    {s : Finset ℕ} (hs : s ⊆ B.primeFactors) :
    |(s.card:ℝ) - ∑ i, bit (P.p i ∈ s)| ≤ F + log B/Y := by
  let t := univ.filter fun i => P.p i ∈ s
  let u := t.image P.p
  have hu : u ⊆ s := by
    intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  have h1 : s \ u ⊆ Icc 1 F ∪ B.primeFactors.filter (fun p : ℕ => Y < log p) := by
    intro p h
    obtain ⟨hp,hpu⟩ := mem_sdiff.mp h
    have prime := (Nat.mem_primeFactors.mp (hs hp)).1
    by_cases he : p ≤ F
    · exact mem_union_left _ (mem_Icc.mpr ⟨prime.pos,he⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hs hp,lt_of_not_ge ?_⟩)
    intro hy
    obtain ⟨i,rfl⟩ := hall p prime (lt_of_not_ge he) hy
    exact hpu (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hp⟩))
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h2
  have ht : (∑ i, bit (P.p i ∈ s)) = (u.card:ℝ) := by
    rw [sum_bit]
    simp [u,t,card_image_of_injective _ P.inj]
  have hu' : (s.card:ℝ) = ((s \ u).card:ℝ) + u.card :=
    by exact_mod_cast (card_sdiff_add_card_eq_card hu).symm
  rw [ht,hu',add_sub_cancel_right,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.cast_le.mpr h2).trans (by
    rw [Nat.cast_add]; exact add_le_add le_rfl (large_drop hb hY))

end ProductBr.PrimeList
