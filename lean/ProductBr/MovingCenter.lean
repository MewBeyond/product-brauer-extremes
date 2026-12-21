import ProductBr.Pace

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr.Moderate

variable {α : Type} {l : Filter α} {T r x y : α → ℝ} {rho : ℝ}

lemma with_sign (b : α → Bool) (hx : Tendsto x l (𝓝 0)) :
    Tendsto (fun i => sign (b i) * x i) l (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def,abs_mul,abs_sign,one_mul,abs_zero] using hx.abs

lemma cancel_width (ht : Tendsto T l atTop) {a : ℝ}
    (h : Tendsto (fun i => x i * width (T i)) l (𝓝 a)) : Tendsto x l (𝓝 0) := by
  refine (h.div_atTop (width_top ht)).congr' ?_
  filter_upwards [(width_rate ht).pos] with i hi
  exact mul_div_cancel_right₀ _ hi.ne'

lemma div_deviation (ht : Tendsto T l atTop)
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0))
    (hy : Tendsto (fun i => y i - x i) l (𝓝 0)) :
    Tendsto (fun i => y i / width (T i)) l (𝓝 0) := by
  simpa only [zero_add,← add_div,sub_add_cancel] using (hy.div_atTop (width_top ht)).add hx

def level (m : ℝ) (b : Bool) (x : ℝ) := sign b * m + x * √m
def argument (m r : ℝ) (b : Bool) (x z : ℝ) :=
  (level m b x + z - sign b * r) / √r

namespace Pace

variable (H : Pace l T r rho)
include H

lemma inner (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0)) :
    Tendsto (fun i => x i/√(r i)) l (𝓝 0) := by
  simpa using ratio_chain (width_rate H.grow).pos hx
    ((width_rate H.grow).less H.rate.root H.log_top (by norm_num))

lemma shift (b : α → Bool) {z : α → ℝ} {a : ℝ}
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0))
    (hz : Tendsto (fun i => z i / mesh (T i)) l (𝓝 a)) :
    Tendsto (fun i => (argument (rho*T i) (r i) (b i) (x i) (z i) - x i)*width (T i))
      l (𝓝 (a/√rho)) := by
  have ha := (hz.sub (with_sign b H.close)).div H.sqrt_rel (sqrt_pos.mpr H.pos).ne'
  have he := ha.sub ((H.inner hx).mul H.sqrt_close)
  rw [sub_zero,mul_zero,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [H.grow.eventually_gt_atTop 0,H.rate.pos] with i hi hj
  have hm := mesh_pos (T i)
  simp only [Pi.div_apply,argument,level,width]
  field_simp
  ring

end Pace

end ProductBr.Moderate
