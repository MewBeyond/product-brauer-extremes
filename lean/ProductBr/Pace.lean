import ProductBr.Speed
import ProductBr.Relative

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr.Moderate

/-- The variance parameter may be centered to accuracy smaller than the sieve depth. -/
structure Pace {α : Type} (l : Filter α) (T r : α → ℝ) (rho : ℝ) : Prop where
  grow : Tendsto T l atTop
  pos : 0 < rho
  close : Tendsto (fun i => (r i - rho*T i)/mesh (T i)) l (𝓝 0)

namespace Pace

variable {α : Type} {l : Filter α} {T r x y : α → ℝ} {rho : ℝ}
variable (H : Pace l T r rho)
include H

lemma log_top : Tendsto (fun i => log (T i)) l atTop := tendsto_log_atTop.comp H.grow

lemma relative : Tendsto (fun i => r i / T i) l (𝓝 rho) := by
  have h := (H.close.mul ((mesh_rate H.grow).less (Rate.power H.grow) H.log_top
    (by norm_num))).add_const rho
  rw [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [H.grow.eventually_gt_atTop 0] with i he
  rw [div_mul_div_cancel₀ (mesh_pos _).ne',sub_div,mul_div_cancel_right₀ _ he.ne',
    sub_add_cancel]

lemma rate : Rate l (fun i => log (T i)) r 1 :=
  (Rate.power H.grow).expand H.log_top H.relative H.pos

lemma center : Pace l T (fun i => rho*T i) rho :=
  ⟨H.grow,H.pos,by simp; exact tendsto_const_nhds⟩

lemma sqrt_rel : Tendsto (fun i => √(r i) / √(T i)) l (𝓝 √rho) := by
  refine H.relative.sqrt.congr' ?_
  filter_upwards [H.rate.pos] with i hi
  rw [sqrt_div hi.le]

lemma sqrt_close :
    Tendsto (fun i => (√(r i) - √(rho*T i)) * width (T i)) l (𝓝 0) := by
  have hp := H.pos
  have h := H.close.div (H.sqrt_rel.add H.center.sqrt_rel) (by positivity)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [H.grow.eventually_gt_atTop 0,H.rate.pos] with i hi hj
  simp only [Pi.div_apply,← add_div,width]
  have hn := mesh_pos (T i)
  field_simp
  nlinarith [sq_sqrt hj.le,sq_sqrt (show 0 ≤ rho*T i by positivity)]

lemma pad_top : Tendsto (fun i => pad (T i)) l atTop :=
  (pad_rate H.grow).huge H.log_top (by norm_num)

lemma tube (h1 : ∀ᶠ i in l, -1 ≤ x i) (h2 : Tendsto (fun i => x i / width (T i)) l (𝓝 0)) :
    ∀ᶠ i in l, Normal.Tube (pad (T i)) (√(r i)) (x i) := by
  have h3 := (pad_rate H.grow).pow 3
  have h4 := H.rate.root
  filter_upwards [h1,H.pad_top.eventually_ge_atTop 8,negligible h4.pos
    (((pad_rate H.grow).pow 8).less h4 H.log_top (by norm_num)),
    negligible (width_rate H.grow).pos h2,negligible h3.pos
    ((width_rate H.grow).less h3 H.log_top (by norm_num))] with i hi h8 hr hu hv
  exact ⟨h8,hr,hi,hu.trans hv⟩

end Pace

end ProductBr.Moderate
