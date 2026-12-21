import ProductBr.Product

noncomputable section
open Finset
namespace ProductBr

open scoped Classical

variable {ι Ω : Type}

lemma sum_budget {s : Finset ι} {f : ι → ℝ} {c d : ℝ} (hd : (s.card:ℝ) ≤ d)
    (hc : 0 ≤ c) (h : ∀ i ∈ s, f i ≤ c) : ∑ i ∈ s, f i ≤ d*c := by
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum h).trans (show ∑ _i ∈ s, c ≤ d*c by
      rw [sum_const,nsmul_eq_mul]; gcongr)

lemma union_loss (s : Finset ι) (H : ι → Prop) :
    (∑ i ∈ s, bit (H i)) - bit (∃ i ∈ s, H i) ≤
      ∑ i ∈ s, ∑ j ∈ s, bit (i ≠ j ∧ H i ∧ H j) := by
  by_cases h : ∃ i ∈ s, H i
  · rw [bit_yes h]
    obtain ⟨j,hj,hH⟩ := h
    rw [show (1:ℝ) = ∑ i ∈ s, bit (i = j) by simp [bit,hj], ← sum_sub_distrib]
    refine sum_le_sum fun i _ => le_trans ?_
      (single_le_sum (f:=fun k => bit (i ≠ k ∧ H i ∧ H k)) (fun _ _ => bit_nn _) hj)
    by_cases e : i = j
    · subst i; simp [hH]
    simp [e,hH]
  rw [bit_no h,sub_zero]
  refine sum_le_sum fun i hi => ?_
  rw [bit_no (show ¬ H i from fun he => h ⟨i,hi,he⟩)]
  exact sum_nonneg fun _ _ => bit_nn _

namespace Law

variable [Fintype Ω] (P : Law Ω)

lemma union_bound {s : Finset ι} {A : ι → Ω → Prop} {c d : ℝ} (hd : (s.card:ℝ) ≤ d)
    (hc : 0 ≤ c) (h : ∀ i ∈ s, P.pr (A i) ≤ c) :
    P.pr (fun x => ∃ i ∈ s, A i x) ≤ d*c :=
  (P.union s A).trans (sum_budget hd hc h)

lemma union_two (A B : Ω → Prop) :
    P.pr (fun x => A x ∨ B x) ≤ P.pr A + P.pr B := by
  unfold pr
  rw [← P.add]
  exact P.mono fun _ => bit_or_le _ _

lemma inclusion_loss (s : Finset ι) (H : ι → Ω → Prop) :
    (∑ i ∈ s, P.pr (H i)) - P.pr (fun x => ∃ i ∈ s, H i x) ≤
      ∑ i ∈ s, ∑ j ∈ s, P.pr (fun x => i ≠ j ∧ H i x ∧ H j x) := by
  have h := P.mono (fun x => union_loss s (fun i => H i x))
  rw [P.sub,P.sum s (fun i x => bit (H i x)),
      P.sum s (fun i x => ∑ j ∈ s, bit (i ≠ j ∧ H i x ∧ H j x))] at h
  simp_rw [P.sum s (fun j x => bit (_ ≠ j ∧ H _ x ∧ H j x))] at h
  exact h

lemma pr_pair [Fintype ι] (Q : Law ι) (A : Ω × ι → Prop) :
    (P.pair Q).pr A = P.E fun x => Q.pr fun y => A (x,y) := P.pair_E Q _

end Law

end ProductBr
