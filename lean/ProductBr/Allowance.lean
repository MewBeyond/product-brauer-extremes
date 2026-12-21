import ProductBr.PinnedPrice

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr.Fast

def tolerance (B : ℝ) := exp ((2/3)*log B)
def exception (d : ℕ) (B : ℝ) := (32*(d:ℝ)^2+1)/(tolerance B/2)^2

lemma tol_pos (B : ℝ) : 0 < tolerance B := exp_pos _

variable {α : Type} {l : Filter α} {Q : α → ℕ} {B : α → ℝ}
variable (h : Tendsto B l atTop)
include h

lemma tol_rate : Rate l (fun i => log (B i)) (fun i => tolerance (B i)) (2/3) :=
  Rate.lin_exp (tendsto_log_atTop.comp h) _

lemma tol_top : Tendsto (fun i => tolerance (B i)) l atTop :=
  (tol_rate h).huge (tendsto_log_atTop.comp h) (by norm_num)

lemma tiny : Tendsto (fun i => tolerance (B i)/B i) l (𝓝 0) :=
  (tol_rate h).less (Rate.power h) (tendsto_log_atTop.comp h) (by norm_num)

lemma exempt (d : ℕ) : Tendsto (fun i => exception d (B i)) l (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp ((tol_top h).atTop_div_const two_pos))

lemma log_small : Tendsto (fun i => log (depth (B i))/tolerance (B i)) l (𝓝 0) := by
  have e := (depth_rate h).lim.mul
    ((Rate.logarithm h).less (tol_rate h) (tendsto_log_atTop.comp h) (by norm_num))
  rw [mul_zero] at e
  refine e.congr' ?_
  filter_upwards [h.eventually_gt_atTop 1] with i hi
  exact div_mul_div_cancel₀ (log_pos hi).ne'

end ProductBr.Fast
