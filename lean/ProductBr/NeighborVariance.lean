import ProductBr.GraphCount

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Study.Estimates

variable {d F : ℕ} {S : Study d F} {A : S.E → S.sample → Prop}
  {L U J ε K : ℝ} (H : S.Estimates A L U J ε)
include H

lemma entry (hJ : 0 ≤ J) (e f : S.E) :
    (S.P.E fun x => bit (A e x)*bit (A f x)) - S.P.pr (A e)*S.P.pr (A f) ≤
      (if f=e then S.P.pr (A e) else 0) + if f ∈ S.graph.near e then J else 0 := by
  have h₀ := mul_nonneg (S.P.pr_nn (A e)) (S.P.pr_nn (A f))
  by_cases he : f=e
  · subst f
    rw [if_pos rfl]
    have h : (S.P.E fun x => bit (A e x)*bit (A e x)) = S.P.pr (A e) :=
      S.P.cong fun _ => by rw [← sq,bit_sq]
    rw [h]
    split <;> linarith
  rw [if_neg he,zero_add]
  by_cases hf : f ∈ S.graph.near e
  · rw [if_pos hf]
    exact (sub_le_self _ h₀).trans
      ((S.P.cong (g:=fun x => bit (A e x ∧ A f x)) (fun _ => (bit_and _ _).symm)).le.trans
        (H.pair e f (Ne.symm he) hf))
  rw [if_neg hf]
  have hd := not_not.mp (mt (S.graph.at_near f e).mpr hf)
  exact sub_nonpos.mpr (Law.separate S.U (H.reads e) (H.reads f) hd).le

lemma row (hJ : 0 ≤ J) (hd : ∀ v, ((S.graph.star v).card:ℝ) ≤ K) (e : S.E) :
    (∑ f, ((S.P.E fun x => bit (A e x)*bit (A f x)) - S.P.pr (A e)*S.P.pr (A f))) ≤
      S.P.pr (A e) + 2*K*J := by
  refine (sum_le_sum (s:=univ) fun f _ => H.entry hJ e f).trans ?_
  rw [sum_add_distrib,sum_ite_mem]
  simp only [univ_inter,sum_const,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (S.graph.degree hd e) hJ) _

theorem variance (hJ : 0 ≤ J) (hd : ∀ v, ((S.graph.star v).card:ℝ) ≤ K) :
    S.P.variance (S.total A) ≤ S.P.E (S.total A) + S.M*(2*K*J) := by
  rw [S.total_eq]
  unfold total tallyOn
  rw [Law.cov_sum _ _ (fun e x => bit (A e x))]
  refine (sum_le_sum (s:=univ) fun e _ => H.row hJ hd e).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]; exact le_rfl

end ProductBr.Study.Estimates
