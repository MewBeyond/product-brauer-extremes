import ProductBr.Process

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr.Fast

def mesh (B : ℝ) := B / √(log B)
def depth (B : ℝ) := ⌈mesh B⌉₊

variable {α : Type} {l : Filter α} {Q : α → ℕ} {B : α → ℝ}
variable (h : Tendsto B l atTop)
include h

lemma mesh_rate : Rate l (fun i => log (B i)) (fun i => mesh (B i)) 1 := by
  convert (Rate.power h).div (Rate.logarithm h).root using 1
  norm_num

lemma relative : Tendsto (fun i => depth (B i) / mesh (B i)) l (𝓝 1) :=
  round_up ((mesh_rate h).huge (tendsto_log_atTop.comp h) zero_lt_one)

lemma depth_rate : Rate l (fun i => log (B i)) (fun i => (depth (B i):ℝ)) 1 :=
  (mesh_rate h).ceil (tendsto_log_atTop.comp h) zero_lt_one

lemma deep : Tendsto (fun i => (depth (B i):ℝ)) l atTop :=
  (depth_rate h).huge (tendsto_log_atTop.comp h) zero_lt_one

lemma light : Tendsto (fun i => depth (B i) / B i) l (𝓝 0) := by
  have h1 := (relative h).div_atTop (sqrt_huge (tendsto_log_atTop.comp h))
  refine h1.congr' ?_
  filter_upwards [h.eventually_gt_atTop 1] with i hi
  have h2 := log_pos hi
  simp only [mesh,Function.comp_apply]
  field_simp

theorem heavy : Tendsto (fun i => weight (depth (B i)) / B i) l atTop := by
  have h1 := (relative h).mul (depth_rate h).lim
  have h2 := h1.pos_mul_atTop (by norm_num) (sqrt_huge (tendsto_log_atTop.comp h))
  refine h2.congr' ?_
  filter_upwards [h.eventually_gt_atTop 1] with i hi
  have h3 := log_pos hi
  have h4 : 0 < B i := by linarith
  simp only [mesh,Function.comp_apply,weight]
  field_simp
  rw [sq_sqrt h3.le]
  ring

lemma saved : Tendsto (fun i => B i / weight (depth (B i))) l (𝓝 0) :=
  by simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp (heavy h)

lemma few (hq : Tendsto Q l atTop) (hl : ∀ᶠ i in l, B i ≤ Time.scale (Q i)) :
    Depth l Q (fun i => depth (B i)) := by
  refine ⟨hq,deep h,squeeze_zero (light h) ?_⟩
  filter_upwards [hl,h.eventually_gt_atTop 0] with i hi hj
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (hj.le.trans hi))]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hj hi

end ProductBr.Fast
