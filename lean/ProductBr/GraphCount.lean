import ProductBr.UniformCenter

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F) (A : S.E → S.sample → Prop)

lemma M_nn : 0 ≤ S.M := Nat.cast_nonneg _

lemma total_nn (x : S.sample) : 0 ≤ S.total A x :=
  sum_nonneg (fun _ _ => bit_nn _)

lemma total_iff (x : S.sample) : 0 < S.total A x ↔ ∃ e, A e x := by
  classical
  rw [total,tallyOn,sum_bit,Nat.cast_pos,card_pos]
  simp [Finset.Nonempty]

lemma sub_total (s : Finset S.E) (x : S.sample) : S.tallyOn A s x ≤ S.total A x :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bit_nn _)

lemma total_eq : S.P.E (S.total A) = ∑ e, S.P.pr (A e) :=
  S.P.sum univ fun e x => bit (A e x)

lemma total_mean : 0 ≤ S.P.E (S.total A) := S.P.nonneg (S.total_nn A)

lemma empty_upper : S.P.pr (fun x => 0 < S.total A x) ≤ S.P.E (S.total A) := by
  rw [S.total_eq]
  refine (S.P.pr_mono ?_).trans (S.P.union univ A)
  intro x hx
  obtain ⟨e,he⟩ := (S.total_iff A x).mp hx
  exact ⟨e,mem_univ _,he⟩

lemma upper_count {r : ℝ} (hr : 0 < r) :
    S.P.pr (fun x => r ≤ S.total A x) ≤ S.P.E (S.total A)/r := by
  rw [le_div_iff₀' hr]
  exact S.P.markov (S.total_nn A) (fun _ h => h)

namespace Estimates

variable {S A} {L U J ε : ℝ} (H : S.Estimates A L U J ε)
include H

theorem mean :
    S.M*L ≤ S.P.E (S.total A) ∧ S.P.E (S.total A) ≤ S.M*U := by
  rw [S.total_eq]
  have h1 := sum_le_sum (s:=univ) (fun e _ => (H.single e).1)
  have h2 := sum_le_sum (s:=univ) (fun e _ => (H.single e).2)
  simpa only [sum_const,card_univ,nsmul_eq_mul,M] using And.intro h1 h2

end Estimates

end ProductBr.Study
