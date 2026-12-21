import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open Finset
namespace ProductBr

open scoped Classical

/-- Real indicator, shared by every finite probability space. -/
def bit (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma bit_yes {p : Prop} (h : p) : bit p = 1 := by simp [bit,h]

@[simp] lemma bit_no {p : Prop} (h : ¬p) : bit p = 0 := by simp [bit,h]

lemma bit_nn (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> simp

lemma bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> simp

lemma bit_sq (p : Prop) : bit p ^ 2 = bit p := by unfold bit; split <;> simp

lemma bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · rw [bit_yes hp, bit_yes (h hp)]
  rw [bit_no hp]
  exact bit_nn q

lemma bit_not (p : Prop) : bit (¬ p) = 1 - bit p := by
  by_cases hp : p <;> simp [hp]

lemma bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases hp : p <;> simp [hp]

lemma bit_or_le (p q : Prop) : bit (p ∨ q) ≤ bit p + bit q := by
  by_cases hp : p
  · simpa [hp] using bit_nn q
  simp [hp]

lemma bit_prod {ι : Type} (s : Finset ι) (p : ι → Prop) :
    bit (∀ i ∈ s, p i) = ∏ i ∈ s, bit (p i) := by
  by_cases h : ∀ i ∈ s, p i
  · exact (bit_yes h).trans (prod_eq_one (fun i hi => bit_yes (h i hi))).symm
  rw [bit_no h]
  push_neg at h
  obtain ⟨i,hi,hp⟩ := h
  exact (prod_eq_zero hi (bit_no hp)).symm

lemma bit_union {ι : Type} (s : Finset ι) (p : ι → Prop) :
    bit (∃ i ∈ s, p i) ≤ ∑ i ∈ s, bit (p i) := by
  by_cases h : ∃ i ∈ s, p i
  · rw [bit_yes h]
    obtain ⟨i,hi,hp⟩ := h
    exact (bit_yes hp).symm.le.trans (single_le_sum (f := fun j => bit (p j))
      (fun j _ => bit_nn _) hi)
  rw [bit_no h]
  exact sum_nonneg (fun _ _ => bit_nn _)

lemma sum_bit {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (∑ i ∈ s, bit (p i)) = (s.filter p).card := by
  calc
    _ = ∑ i ∈ s, if p i then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : p i <;> simp [h]
    _ = _ := by rw [← sum_filter]; simp

/-- Probability mass function on a finite type, zeros allowed. -/
structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Law
variable {Ω : Type} [Fintype Ω] (P : Law Ω)

def E (f : Ω → ℝ) : ℝ := ∑ x, P.w x * f x

def pr (A : Ω → Prop) : ℝ := P.E fun x => bit (A x)

lemma ext {P Q : Law Ω} (h : ∀ x, P.w x = Q.w x) : P = Q := by
  cases P; cases Q
  congr
  exact funext h

lemma atom_le (x : Ω) : P.w x ≤ 1 :=
  (single_le_sum (f := P.w) (fun i _ => P.nn i) (mem_univ x)).trans P.total.le

lemma cong {f g : Ω → ℝ} (h : ∀ x, f x = g x) : P.E f = P.E g :=
  congrArg P.E (funext h)

lemma mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : P.E f ≤ P.E g :=
  sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nn x))

@[simp] lemma const (b : ℝ) : P.E (fun _ => b) = b := by
  rw [E, ← sum_mul, P.total, one_mul]

lemma nonneg {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.E f :=
  sum_nonneg fun i _ => mul_nonneg (P.nn i) (h i)

lemma upper {f : Ω → ℝ} {b : ℝ} (h : ∀ x, f x ≤ b) : P.E f ≤ b :=
  (P.mono (g := fun _ => b) h).trans (P.const b).le

lemma lower {f : Ω → ℝ} {b : ℝ} (h : ∀ x, b ≤ f x) : b ≤ P.E f :=
  (P.const b).symm.le.trans (P.mono h)

lemma add (f g : Ω → ℝ) :
    P.E (fun x => f x + g x) = P.E f + P.E g := by
  simp only [E,mul_add,sum_add_distrib]

lemma sub (f g : Ω → ℝ) :
    P.E (fun x => f x - g x) = P.E f - P.E g := by
  simp only [E,mul_sub,sum_sub_distrib]

lemma mul (c : ℝ) (f : Ω → ℝ) :
    P.E (fun x => c * f x) = c * P.E f := by
  simp only [E,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma mulR (c : ℝ) (f : Ω → ℝ) :
    P.E (fun x => f x * c) = P.E f * c := by
  simp only [E,sum_mul,mul_assoc]

lemma sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ) :
    P.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.E (f i) := by
  simp only [E,mul_sum]
  rw [sum_comm]

lemma abs_le (f : Ω → ℝ) : |P.E f| ≤ P.E fun x => |f x| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun x _ => by rw [abs_mul,abs_of_nonneg (P.nn x)]

lemma pr_nn (A : Ω → Prop) : 0 ≤ P.pr A := P.nonneg fun _ => bit_nn _

lemma pr_le (A : Ω → Prop) : P.pr A ≤ 1 := P.upper fun _ => bit_le _

lemma pr_mono {A B : Ω → Prop} (h : ∀ x, A x → B x) : P.pr A ≤ P.pr B :=
  P.mono fun x => bit_mono (h x)

lemma pr_cong {A B : Ω → Prop} (h : ∀ x, A x ↔ B x) : P.pr A = P.pr B :=
  congrArg P.pr (funext fun x => propext (h x))

lemma pr_not (A : Ω → Prop) : P.pr (fun x => ¬ A x) = 1 - P.pr A := by
  simp only [pr,bit_not,P.sub,P.const]

lemma union {ι : Type} (s : Finset ι) (A : ι → Ω → Prop) :
    P.pr (fun x => ∃ i ∈ s, A i x) ≤ ∑ i ∈ s, P.pr (A i) := by
  unfold pr
  rw [← P.sum s (fun i x => bit (A i x))]
  exact P.mono fun x => bit_union s (fun i => A i x)

lemma pr_atom (x : Ω) : P.pr (fun y => y = x) = P.w x := by
  simp [pr,E,bit]

end Law

end ProductBr
