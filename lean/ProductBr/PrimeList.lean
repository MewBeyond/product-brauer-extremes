import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Finset Real
namespace ProductBr

/-- A squarefree auxiliary level indexed by distinct rational primes. -/
structure PrimeList (ι : Type) where
  p : ι → ℕ
  prime : ∀ i, Nat.Prime (p i)
  inj : Function.Injective p

lemma count_numbers {α : Type} (s : Finset α) (m : α → ℕ) (h : Function.Injective m)
    {R : ℝ} (hR : 0 ≤ R) (hl : ∀ i ∈ s, 0 < m i) (hu : ∀ i ∈ s, (m i : ℝ) ≤ R) :
    (s.card : ℝ) ≤ R := by
  have h1 : s.card ≤ (Icc 1 ⌊R⌋₊).card := by
    refine card_le_card_of_injOn m ?_ h.injOn
    intro i hi
    exact mem_Icc.mpr ⟨hl i hi,Nat.le_floor (hu i hi)⟩
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h1
  exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hR)

namespace PrimeList
variable {ι : Type} (P : PrimeList ι)

def norm (i : ι) : ℝ := P.p i
def cost (i : ι) : ℝ := log (P.norm i)
def level (s : Finset ι) := ∏ i ∈ s, P.p i
def scale (s : Finset ι) := ∑ i ∈ s, P.cost i

lemma two (i : ι) : 2 ≤ P.norm i := by
  unfold norm; exact_mod_cast (P.prime i).two_le

lemma pos (i : ι) : 0 < P.norm i := by linarith [P.two i]

lemma cost_pos (i : ι) : 0 < P.cost i := Real.log_pos (by linarith [P.two i])

lemma level_pos (s : Finset ι) : 0 < P.level s :=
  prod_pos (fun i _ => (P.prime i).pos)

lemma factors (s : Finset ι) : (P.level s).primeFactors = s.image P.p := by
  have h : ∀ q ∈ s.image P.p, Nat.Prime q := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact P.prime i
  have H := Nat.primeFactors_prod h
  rw [prod_image P.inj.injOn] at H
  exact H

lemma injective : Function.Injective P.level := by
  intro s t h
  apply image_injective P.inj
  rw [← P.factors,← P.factors,h]

lemma scale_eq (s : Finset ι) : P.scale s = log (P.level s) := by
  rw [level,Nat.cast_prod,Real.log_prod s (fun i => (P.p i : ℝ)) (fun i _ => (P.pos i).ne')]
  rfl

lemma count {R : ℝ} {s : Finset ι} (h : ∀ i ∈ s, P.cost i ≤ R) :
    (s.card : ℝ) ≤ exp R := by
  refine count_numbers s P.p P.inj (exp_pos R).le (fun i _ => (P.prime i).pos) ?_
  exact fun i hi => (log_le_iff_le_exp (P.pos i)).mp (h i hi)

lemma count_supports {R : ℝ} {s : Finset (Finset ι)} (h : ∀ t ∈ s, P.scale t ≤ R) :
    (s.card : ℝ) ≤ exp R := by
  refine count_numbers s P.level P.injective (exp_pos R).le (fun i _ => P.level_pos i) ?_
  intro t ht
  have h0 : (0:ℝ) < P.level t := by exact_mod_cast P.level_pos t
  exact (log_le_iff_le_exp h0).mp (by rw [← P.scale_eq]; exact h t ht)

end PrimeList

end ProductBr
