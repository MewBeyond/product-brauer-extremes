import ProductBr.FactorialGap
import ProductBr.PrimeFactorial

noncomputable section
open Finset Real
namespace ProductBr.Block

open scoped Classical

def radius (Y : ℝ) (j : ℕ) := (1/2:ℝ)^j * Y

lemma locate {x Y : ℝ} (hx : 0 < x) (h : x ≤ Y) :
    ∃ j, radius Y j / 2 < x ∧ x ≤ radius Y j := by
  have hY := hx.trans_le h
  obtain ⟨j,hl,hu⟩ := exists_nat_pow_near_of_lt_one (div_pos hx hY)
    ((div_le_one hY).mpr h) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [lt_div_iff₀ hY,pow_succ] at hl
  exact ⟨j,by unfold radius; linarith,(div_le_iff₀ hY).mp hu⟩

lemma half_index {s : Finset ℕ} : (∑ j ∈ s, j * (1/2:ℝ)^j) ≤ 2 := by
  have h : ∀ n : ℕ, (∑ j ∈ range n, j*(1/2:ℝ)^j) = 2 - 2*(n+1)*(1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; push_cast; ring
  let n := s.sup id + 1
  have hs : s ⊆ range n := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)).trans ?_
  rw [h]
  exact sub_le_self _ (by positivity)

lemma budget (s : Finset ℕ) (u : ℕ) (hu : 0 < u) {Y : ℝ} (hY : 0 ≤ Y) :
    (∑ j ∈ s, 2 * ((u+j:ℕ) : ℝ) * radius Y j) ≤ 12 * (u*Y) := by
  have h1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  calc
    _ = 2 * ((u:ℝ) * (∑ j ∈ s, (1/2:ℝ)^j) + ∑ j ∈ s, j*(1/2:ℝ)^j) * Y := by
      rw [mul_sum,← sum_add_distrib,mul_sum,sum_mul]
      refine sum_congr rfl fun j _ => ?_
      unfold radius; push_cast; ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith only [h1,half_index (s := s),half_series (s := s)]) hY

variable {ι : Type} [Fintype ι]

def dyadic (P : PrimeList ι) (S : Finset ι) (u : ℕ) (hu : 0 < u)
    (Y : ℝ) (ht : ∀ i, P.cost i ≤ Y) : Partition S :=
  let j := fun i => (locate (P.cost_pos i) (ht i)).choose
  { J := univ.image j
    B := fun n => univ.filter fun i => i ∉ S ∧ j i = n
    depth := fun n => u+n
    pos := fun _ _ => by omega
    outside := fun _ _ => disjoint_left.mpr fun _ hi hm => (mem_filter.mp hm).2.1 hi
    pairwise := fun _ _ _ _ h => disjoint_left.mpr fun _ hi hm =>
      h ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hm).2.2)
    cover := fun i hi => ⟨j i,mem_image_of_mem _ (mem_univ i),mem_filter.mpr
      ⟨mem_univ i,hi,rfl⟩⟩ }

variable (P : PrimeList ι) (S : Finset ι) {u : ℕ} (hu : 0 < u)
  {Y : ℝ} (ht : ∀ i, P.cost i ≤ Y)

lemma dyadic_member {j : ℕ} {i : ι} (h : i ∈ (dyadic P S u hu Y ht).B j) :
    radius Y j/2 < P.cost i ∧ P.cost i ≤ radius Y j := by
  have he : (locate (P.cost_pos i) (ht i)).choose = j := (mem_filter.mp h).2.2
  rw [← he]
  exact (locate (P.cost_pos i) (ht i)).choose_spec

lemma dyadic_min (hmin : ∀ i, 1 ≤ P.cost i) (j : ℕ)
    (h : j ∈ (dyadic P S u hu Y ht).J) : 1 ≤ radius Y j := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (hmin i).trans (locate (P.cost_pos i) (ht i)).choose_spec.2

lemma dyadic_card (j : ℕ) :
    (((dyadic P S u hu Y ht).B j).card : ℝ) ≤ exp (radius Y j) :=
  P.count (fun _ hi => (dyadic_member P S hu ht hi).2)

end ProductBr.Block
