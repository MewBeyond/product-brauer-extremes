import ProductBr.Coordinates

noncomputable section
open Finset Real
namespace ProductBr

open scoped Classical

/-- Cost in a finite linear expansion. An atom pays for all the
coordinates that it reads. The alphabet does not enter the cost. -/
inductive Charge {ι A : Type} (w : ι → ℝ) : ((ι → A) → ℝ) → ℝ → Prop
  | atom (s : Finset ι) (f : (ι → A) → ℝ) (hf : Reads s f) (hb : ∀ x, |f x| ≤ 1) :
      Charge w f (exp (∑ i ∈ s, w i))
  | sum {J : Type} (s : Finset J) (f : J → (ι → A) → ℝ) (c : J → ℝ)
      (h : ∀ j ∈ s, Charge w (f j) (c j)) :
      Charge w (fun x => ∑ j ∈ s, f j x) (∑ j ∈ s, c j)
  | add {f g : (ι → A) → ℝ} {c d : ℝ} (hf : Charge w f c) (hg : Charge w g d) :
      Charge w (fun x => f x + g x) (c+d)
  | scale (a : ℝ) {f : (ι → A) → ℝ} {c : ℝ} (ha : |a| ≤ 1) (hf : Charge w f c) :
      Charge w (fun x => a * f x) c
  | more {f : (ι → A) → ℝ} {c d : ℝ} (hf : Charge w f c) (hc : c ≤ d) :
      Charge w f d

namespace Charge
variable {ι A : Type} {w : ι → ℝ} {f g : (ι → A) → ℝ} {c d : ℝ}

lemma nn (h : Charge w f c) : 0 ≤ c := by
  induction h with
  | atom => exact (exp_pos _).le
  | sum _ _ _ _ ih => exact sum_nonneg ih
  | add _ _ h k => exact add_nonneg h k
  | scale _ _ _ ih => exact ih
  | more _ h ih => exact ih.trans h

lemma one : Charge w (fun _ : ι → A => 1) 1 := by
  have H := atom (A := A) (w := w) ∅ (fun _ => 1)
    (fun _ _ _ => rfl) (fun _ => by simp)
  simpa using H

lemma sub (hf : Charge w f c) (hg : Charge w g d) :
    Charge w (fun x => f x - g x) (c+d) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    hf.add (scale (-1) (by simp) hg)

lemma against (hw : ∀ i, 0 ≤ w i) (s : Finset ι)
    (hs : Reads s f) (hb : ∀ x, |f x| ≤ 1) (hg : Charge w g d) :
    Charge w (fun x => f x * g x) (exp (∑ i ∈ s, w i) * d) := by
  induction hg with
  | atom t h ht bh =>
    refine (atom (s ∪ t) _ ?_ ?_).more ?_
    · intro x y he
      exact congrArg₂ (· * ·) (hs x y (fun i hi => he i (mem_union_left _ hi)))
        (ht x y (fun i hi => he i (mem_union_right _ hi)))
    · intro x; rw [abs_mul]
      exact mul_le_one₀ (hb x) (abs_nonneg _) (bh x)
    · rw [← exp_add,exp_le_exp]
      exact le_of_le_of_eq (le_add_of_nonneg_right
        (sum_nonneg (s := s ∩ t) (fun i _ => hw i))) sum_union_inter
  | sum t h b _ ih =>
    simp only [mul_sum]
    exact sum t _ _ ih
  | add _ _ h k =>
    simp only [mul_add]
    exact h.add k
  | scale a ha _ ih =>
    simp_rw [mul_left_comm (f _) a]
    exact scale a ha ih
  | more _ h ih =>
    exact ih.more (mul_le_mul_of_nonneg_left h (exp_pos _).le)

lemma mul (hw : ∀ i, 0 ≤ w i) (hf : Charge w f c) (hg : Charge w g d) :
    Charge w (fun x => f x * g x) (c*d) := by
  induction hf with
  | atom t h ht bh => exact against hw t ht bh hg
  | sum t h b _ ih =>
    simp only [sum_mul]
    exact sum t _ _ ih
  | add _ _ h k =>
    simp only [add_mul]
    exact h.add k
  | scale a ha _ ih =>
    simp only [mul_assoc]
    exact scale a ha ih
  | more _ h ih => exact ih.more (mul_le_mul_of_nonneg_right h hg.nn)

lemma product {J : Type} (hw : ∀ i, 0 ≤ w i) (s : Finset J)
    (F : J → (ι → A) → ℝ) (C : J → ℝ) (h : ∀ j ∈ s, Charge w (F j) (C j)) :
    Charge w (fun x => ∏ j ∈ s, F j x) (∏ j ∈ s, C j) := by
  induction s using Finset.induction with
  | empty => simpa using (one (w := w) (A := A))
  | @insert j s hj ih =>
    simp only [prod_insert hj]
    exact mul hw (h j (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

end Charge

/-- Discrepancy only for bounded tests of specified coordinates. -/
def Levels {ι A : Type} [Fintype (ι → A)]
    (P Q : Law (ι → A)) (w : ι → ℝ) (r : ℝ) : Prop :=
  ∀ (s : Finset ι) (f : (ι → A) → ℝ), Reads s f → (∀ x, |f x| ≤ 1) →
    |P.E f - Q.E f| ≤ r * exp (∑ i ∈ s, w i)

lemma charge_compare {ι A : Type} [Fintype (ι → A)] {P Q : Law (ι → A)}
    {w : ι → ℝ} {r c : ℝ} (hr : 0 ≤ r) (h : Levels P Q w r)
    {f : (ι → A) → ℝ} (hf : Charge w f c) :
    |P.E f - Q.E f| ≤ r * c := by
  induction hf with
  | atom s g hg hb => exact h s g hg hb
  | sum s g b _ ih =>
    rw [P.sum s g,Q.sum s g,← sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum ih)
  | @add f g c d _ _ a b =>
    rw [P.add,Q.add,mul_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add a b)
  | scale a ha _ ih =>
    rw [P.mul,Q.mul,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans ih
  | more _ h ih => exact ih.trans (mul_le_mul_of_nonneg_left h hr)

end ProductBr
