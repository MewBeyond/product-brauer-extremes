import ProductBr.Depth

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr

namespace Window

def weight (u : ℕ) := (u:ℝ)*log u
def slope (d : ℕ) (C : ℝ) := 5 * (d:ℝ)^2 * scale C

end Window

namespace Depth

variable {α : Type} {l : Filter α} {Q u : α → ℕ} {d F : ℕ} {C rho : ℝ}
  (H : Depth l Q u)
include H

theorem weight_top : Tendsto (fun i => weight (u i)) l atTop :=
  H.diverge.atTop_mul_atTop₀ (tendsto_log_atTop.comp H.diverge)

lemma light : Tendsto (fun i => weight (u i) / log (Q i)) l (𝓝 0) := by
  have he := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp H.scale_top
  refine squeeze_zero he ?_
  filter_upwards [H.grow.eventually_ge_atTop 2,H.diverge.eventually_ge_atTop 1,
    negligible (H.scale_top.eventually_gt_atTop 0) H.small] with i hi hu hl
  have hp := Time.positive_log hi
  have hn := log_nonneg hu
  have h1 : log (u i) ≤ Time.scale (Q i) :=
    (log_le_sub_one_of_pos (zero_lt_one.trans_le hu)).trans (by linarith)
  simp only [Function.comp_apply,exp_neg,Time.restore hi,← div_eq_mul_inv,weight,
    abs_of_nonneg (show 0 ≤ (u i:ℝ)*log (u i)/log (Q i) by positivity),sq]
  exact div_le_div_of_nonneg_right (mul_le_mul hl h1 hn (by linarith)) hp.le

lemma depth_light : Tendsto (fun i => (u i:ℝ)/weight (u i)) l (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp H.diverge)).congr' ?_
  filter_upwards [H.diverge.eventually_gt_atTop 0] with i hi
  simp only [Function.comp_apply,weight]
  field_simp

lemma save_rate : Rate l (fun i => weight (u i)) (fun i => saving (u i)) (-1/4) := by
  refine Rate.exponential (f:=fun i => -(weight (u i))/4) (tendsto_const_nhds.congr' ?_)
  filter_upwards [H.weight_top.eventually_gt_atTop 0] with i hi
  field_simp

lemma penalty_rate (k B : ℝ) :
    Rate l (fun i => weight (u i)) (fun i => Poi.penalty k B (u i)) (-(1/(k+2))) := by
  have h1 := (H.depth_light.const_mul (2*Poi.constant k B)).sub_const (1/(k+2))
  rw [mul_zero,zero_sub] at h1
  apply Rate.exponential
  refine h1.congr' ?_
  filter_upwards [H.weight_top.eventually_gt_atTop 0] with i hi
  rw [sub_div,mul_div_assoc]
  congr 1
  rw [eq_div_iff hi.ne']
  unfold weight
  ring

theorem cost_log (C : ℝ) (d F : ℕ) :
    Tendsto (fun i => loss d F C (u i) / u i) l (𝓝 (slope d C)) := by
  have h := ((tendsto_const_nhds (x:=(omitTo F C:ℝ))).div_atTop H.diverge).add_const (slope d C)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [H.diverge.eventually_gt_atTop 0] with i hi
  rw [loss,add_div,← mul_assoc, mul_div_cancel_right₀ _ hi.ne']; rfl

end Depth

end ProductBr
