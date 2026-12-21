import ProductBr.Cutoff

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr.Fast

structure Track {α : Type} (l : Filter α) (Q : α → ℕ) (B : α → ℝ) : Prop where
  grow : Tendsto Q l atTop
  speed : Tendsto B l atTop
  upper : ∀ᶠ i in l, B i ≤ Time.scale (Q i)

namespace Track

variable {α : Type} {l : Filter α} {Q : α → ℕ} {B : α → ℝ}
variable {C rho : ℝ} (H : Track l Q B)
include H

theorem pull {β : Type} {n : Filter β} {u : β → α} (hu : Tendsto u n l) :
    Track n (fun i => Q (u i)) (fun i => B (u i)) :=
  ⟨H.grow.comp hu,H.speed.comp hu,hu.eventually H.upper⟩

lemma ready : Depth l Q (fun i => depth (B i)) := few H.speed H.grow H.upper

lemma rare {f : α → ℝ} {a : ℝ} (h : Rate l B f a) :
    Rate l (fun i => weight (depth (B i))) f 0 := by
  simpa only [mul_zero] using h.rescale (saved H.speed) (H.speed.eventually_gt_atTop 0)

lemma loss_rate (C : ℝ) (d F : ℕ) :
    Tendsto (fun i => loss d F C (depth (B i))/B i) l (𝓝 0) := by
  simpa only [mul_zero] using ratio_chain (H.ready.diverge.eventually_gt_atTop 0)
    (H.ready.cost_log C d F) (light H.speed)

lemma radius_rate (C : ℝ) (d F : ℕ) :
    Tendsto (fun i => radius d F C (depth (B i))/B i) l (𝓝 0) := by
  simpa only [radius,← add_div,add_zero] using (H.loss_rate C d F).add (light H.speed)

lemma close_mean (F : ℕ) (hc : 1 ≤ C) (hr : 1/2 ≤ rho ∧ rho ≤ 1) :
    Tendsto (fun i => (mean (Q i) F C (depth (B i)) rho - rho*Time.scale (Q i)) / B i)
      l (𝓝 0) := by
  simpa only [mul_zero] using ratio_chain (H.ready.diverge.eventually_gt_atTop 0)
    (H.ready.mean_error F hc hr) (light H.speed)

lemma mean_pos (F : ℕ) (hc : 1 ≤ C) (hr : 1/2 ≤ rho ∧ rho ≤ 1) :
    ∀ᶠ i in l, 0 ≤ mean (Q i) F C (depth (B i)) rho := by
  filter_upwards [(H.ready.relative_mean F hc hr).eventually
    (lt_mem_nhds (by linarith [hr.1] : 0 < rho)),H.ready.scale_top.eventually_gt_atTop 0]
    with i hi hj
  exact ((div_pos_iff_of_pos_right hj).mp hi).le

end Track

end ProductBr.Fast
