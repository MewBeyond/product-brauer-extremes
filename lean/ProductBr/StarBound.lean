import ProductBr.ManyLeaves

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Study.Estimates

variable {d F : ℕ} {S : Study d F} {A : S.E → S.sample → Prop}
  {L U J ε K : ℝ} (H : S.Estimates A L U J ε)
include H

theorem high (hL : 0 < L) (hK : 0 < K) (v : S.V) (hd : K ≤ S.degree v)
    {δ : ℝ} (hf : ∀ e, v ∈ S.graph.ends e →
      (S.U v).pr (fun y => S.pinnedPr A e v y < L) ≤ δ) :
    S.P.pr (fun x => S.total A x ≤ K*L/4) ≤ 8/(K*L) + 2*δ := by
  let fail := fun y => S.degree v/2 < S.weak A v y L
  let bad := fun x => S.total A x ≤ K*L/4
  calc
    _ = (S.U v).E (fun y => S.P.pr (fun x => bad (Function.update x v y))) :=
      Law.pr_condition S.U v bad
    _ ≤ (S.U v).E (fun y => 8/(K*L) + bit (fail y)) := by
      refine (S.U v).mono fun y => ?_
      by_cases hy : fail y
      · rw [bit_yes hy]
        exact (S.P.pr_le _).trans (le_add_of_nonneg_of_le (by positivity) le_rfl)
      rw [bit_no hy,add_zero]
      exact H.conditional v hL hK hd (not_lt.mp hy)
    _ ≤ _ := by
      rw [Law.add _ (fun _ => 8/(K*L)) (fun y => bit (fail y)),Law.const]
      exact add_le_add_left (weak_rare v hf (hK.trans_le hd)) _

/-- No hypothesis on the maximum degree. The same cutoff K may be used
for both the heavy star and covariance arguments. -/
theorem graph (hL : 0 < L) (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hK : 0 < K) (hkm : K ≤ S.M) :
    S.P.pr (fun x => S.total A x ≤ K*L/4) ≤ 8/(K*L) + 2*ε + 8*K*J/(S.M*L^2) := by
  by_cases hd : ∀ v, S.degree v ≤ K
  · refine (H.low hL hJ hK hkm hd).trans (add_le_add_right ?_ _)
    exact le_add_of_le_of_nonneg
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  push_neg at hd
  obtain ⟨v,hv⟩ := hd
  have hm := hK.trans_le hkm
  exact le_add_of_le_of_nonneg (H.high hL hK v hv.le (fun e h => H.frozen e v h)) (by positivity)

omit H in
/-- A single preselected maximum-degree vertex suffices. Only adjacent
pairs of distinct edges enter the covariance bound. -/
theorem one_center (v : S.V) (hv : ∀ u, S.degree u ≤ S.degree v)
    (hL : 0 < L) (hJ : 0 ≤ J) (hε : 0 ≤ ε) (hK : 0 < K) (hkm : K ≤ S.M)
    (hr : ∀ e, Reads (S.graph.ends e) (fun x => bit (A e x)))
    (hp : ∀ e, L ≤ S.P.pr (A e))
    (hp₂ : ∀ e f, e ≠ f → f ∈ S.graph.near e →
      S.P.pr (fun x => A e x ∧ A f x) ≤ J)
    (hf : ∀ e, v ∈ S.graph.ends e →
      (S.U v).pr (fun y => S.pinnedPr A e v y < L) ≤ ε) :
    S.P.pr (fun x => S.total A x ≤ K*L/4) ≤ 8/(K*L) + 2*ε + 8*K*J/(S.M*L^2) := by
  have G : S.Estimates A L 1 J 1 :=
    ⟨hr,fun e => ⟨hp e,S.P.pr_le _⟩,hp₂,fun _ u _ => (S.U u).pr_le _⟩
  by_cases hd : S.degree v ≤ K
  · refine (G.low hL hJ hK hkm (fun u => (hv u).trans hd)).trans (add_le_add_right ?_ _)
    exact le_add_of_le_of_nonneg
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have hm := hK.trans_le hkm
  exact le_add_of_le_of_nonneg (G.high hL hK v (le_of_not_ge hd) hf) (by positivity)

end ProductBr.Study.Estimates
