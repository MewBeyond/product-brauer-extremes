import ProductBr.Star

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Study.Estimates

variable {d F : ℕ} {S : Study d F} {A : S.E → S.sample → Prop}
  {L U J ε K : ℝ} (H : S.Estimates A L U J ε)
variable (v : S.V)
  (hf : ∀ e, v ∈ S.graph.ends e →
      (S.U v).pr (fun y => S.pinnedPr A e v y < L) ≤ ε)
include hf

lemma weak_mean : ((S.U v).E fun y => S.weak A v y L) ≤ S.degree v*ε := by
  have h : S.degree v*ε = ∑ _e ∈ S.graph.star v, ε := by simp [degree]
  unfold weak
  rw [h,Law.sum _ _ (fun e y => bit (S.pinnedPr A e v y < L))]
  exact sum_le_sum fun e he => hf e ((S.graph.at_star e v).mp he)

lemma weak_rare (hd : 0 < S.degree v) :
    ((S.U v).pr fun y => S.degree v/2 < S.weak A v y L) ≤ 2*ε := by
  have he := (S.U v).markov (f:=fun y => S.weak A v y L) (b:=S.degree v/2)
    (p:=fun y => S.degree v/2 < S.weak A v y L)
    (fun _ => sum_nonneg (fun _ _ => bit_nn _)) (fun _ h => h.le)
  apply le_of_mul_le_mul_left _ (half_pos hd)
  exact he.trans ((weak_mean v hf).trans (le_of_eq (by ring)))

omit hf
include H
theorem conditional (hL : 0 < L) (hK : 0 < K) (hd : K ≤ S.degree v)
    {y : S.Ω v} (hy : S.weak A v y L ≤ S.degree v/2) :
    S.P.pr (fun x => S.total A (Function.update x v y) ≤ K*L/4) ≤ 8/(K*L) := by
  have hm : K*L/2 ≤ S.P.E (S.leaves A v y) := by
    refine le_trans ?_ (S.leaf_bound A v y L)
    nlinarith only [mul_le_mul_of_nonneg_right
      (show K/2 ≤ S.degree v-S.weak A v y L by linarith only [hd,hy]) hL.le]
  have hp := (half_pos (mul_pos hK hL)).trans_le hm
  have hv : S.P.variance (S.leaves A v y) ≤ S.P.E (S.leaves A v y)+0 := by
    rw [add_zero]; exact S.star_variance A v y H.reads
  refine (S.P.lower_event (x:=K*L/4) _ hp hv (by linarith) (fun x h =>
    (S.sub_total A (S.graph.star v) (Function.update x v y)).trans h)).trans ?_
  rw [mul_zero,zero_div,add_zero]
  exact (div_le_div_of_nonneg_left (by norm_num) (half_pos (mul_pos hK hL)) hm).trans
    (le_of_eq (by ring))

end ProductBr.Study.Estimates
