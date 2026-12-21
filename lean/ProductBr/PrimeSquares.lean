import ProductBr.PrimeFactorial
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open Finset Real
namespace ProductBr

lemma recip_telescope (n : ℕ) :
    (∑ i ∈ Icc 1 n, ((i:ℝ)⁻¹)^2) ≤ 2 - (n:ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    by_cases he : n = 0
    · subst n; norm_num
    have hn : (0:ℝ) < n := by positivity
    have h : (((n+1:ℕ) : ℝ)⁻¹)^2 ≤ (n:ℝ)⁻¹ - ((n+1:ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp; nlinarith
    linarith

lemma recip_squares (s : Finset ℕ) (h : ∀ i ∈ s, 0 < i) :
    (∑ i ∈ s, ((i:ℝ)⁻¹)^2) ≤ 2 := by
  have sub : s ⊆ Icc 1 (s.sup id) := fun i hi => mem_Icc.mpr ⟨h i hi,le_sup (f := id) hi⟩
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
    ((recip_telescope _).trans (sub_le_self _ (by positivity)))

lemma PrimeList.squares {ι : Type} (P : PrimeList ι) (s : Finset ι) :
    (∑ i ∈ s, (P.norm i)⁻¹^2) ≤ 2 := by
  have h : ∀ n ∈ s.image P.p, 0 < n := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact (P.prime i).pos
  have hr := recip_squares _ h
  rw [sum_image P.inj.injOn] at hr
  exact hr

lemma harmonic_sum (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Icc 1 n, (i:ℝ)⁻¹ := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

namespace Mertens

def den (s : Finset ℕ) := ∏ p ∈ s, p

def mass (s : Finset ℕ) := (den s : ℝ)⁻¹

def product (s : Finset ℕ) := ∏ p ∈ s, (1 + (p:ℝ)⁻¹)

lemma product_pos (s : Finset ℕ) : 0 < product s := prod_pos (fun _ _ => by positivity)

lemma mass_nn (s : Finset ℕ) : 0 ≤ mass s := by unfold mass; positivity

lemma expand (s : Finset ℕ) :
    product s = ∑ t ∈ s.powerset, mass t := by
  simp only [product,prod_one_add,mass,den,Nat.cast_prod,prod_inv_distrib]

lemma harmonic_lower (n : ℕ) :
    (harmonic n : ℝ) ≤ 2 * product (n+1).primesBelow := by
  let s := (n+1).primesBelow
  let t := (range (n.sqrt+1)).erase 0
  let f : Finset ℕ × ℕ → ℕ := fun z => z.2^2 * den z.1
  have h : Icc 1 n ⊆ (s.powerset ×ˢ t).image f := by
    refine Subset.trans ?_ (Nat.smoothNumbersUpTo_subset_image n (n+1))
    intro i hi
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨b,Nat.mem_smoothNumbers_of_lt a (by omega)⟩
  rw [harmonic_sum]
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ _ => by positivity)).trans ?_
  have he : (∑ z ∈ s.powerset ×ˢ t, (f z : ℝ)⁻¹) =
      (∑ i ∈ t, (i:ℝ)⁻¹^2) * product s := by
    rw [expand,sum_product,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by simp [f,mass,mul_comm,inv_pow]
  rw [he]
  exact mul_le_mul_of_nonneg_right (recip_squares t fun i hi =>
    Nat.pos_of_ne_zero (mem_erase.mp hi).1) (product_pos _).le

end Mertens

end ProductBr
