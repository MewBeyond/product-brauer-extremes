import ProductBr.MovingCenter

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr.Moderate

variable {α : Type} {l : Filter α} {T r x y : α → ℝ} {rho : ℝ}

variable (H : Pace l T r rho)
include H

lemma Pace.quadratic
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0))
    (hy : Tendsto (fun i => y i / width (T i)) l (𝓝 0)) :
    Tendsto (fun i => x i*y i / √(r i)) l (𝓝 0) := by
  have h := (hx.mul hy).mul (((width_rate H.grow).pow 2).less H.rate.root H.log_top
    (by norm_num))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [(width_rate H.grow).pos] with i hi
  rw [div_mul_div_comm,← sq,div_mul_div_cancel₀ (pow_ne_zero 2 hi.ne')]

lemma Pace.cubic (b : α → Bool)
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0))
    (hy : Tendsto (fun i => y i - x i) l (𝓝 0)) :
    Tendsto (fun i => Normal.cube (b i) (√(r i)) (y i) -
      Normal.cube (b i) (√(rho*T i)) (x i)) l (𝓝 0) := by
  have hw := div_deviation H.grow hx hy
  have h1 := hy.mul (((H.quadratic hw hw).add (H.quadratic hx hw)).add (H.quadratic hx hx))
  have h2 := ((H.quadratic hx hx).mul (H.center.inner hx)).mul (cancel_width H.grow H.sqrt_close)
  have hh := (h1.sub h2).div_const 6
  simp only [zero_add,mul_zero,sub_zero,zero_div] at hh
  refine (with_sign b hh).congr' ?_
  filter_upwards [H.rate.pos,H.center.rate.pos] with i hi hj
  unfold Normal.cube
  field_simp
  ring

omit H in
lemma gaussian_shift (ht : Tendsto T l atTop) {a : ℝ}
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0))
    (hy : Tendsto (fun i => (y i-x i)*width (T i)) l (𝓝 a)) :
    Tendsto (fun i => log (Normal.bar (y i)) - log (Normal.bar (x i))) l (𝓝 0) := by
  have hh := (cancel_width ht hy).abs
  have he := (((tendsto_const_nhds (x:=(1:ℝ))).add hh).div_atTop (width_top ht)).add hx.abs
  have h := (he.mul hy.abs).const_mul 4
  simp only [abs_zero,zero_add,zero_mul,mul_zero] at h
  refine squeeze_zero h ?_
  filter_upwards [(width_rate ht).pos] with i hi
  refine (Normal.log_modulus _ _).trans (le_of_eq ?_)
  rw [abs_div,abs_mul, abs_of_pos hi]
  field_simp
  ring

lemma Pace.moved (b : α → Bool) {a : ℝ}
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0))
    (hy : Tendsto (fun i => (y i-x i)*width (T i)) l (𝓝 a)) :
    Tendsto (fun i => Normal.main (b i) (√(r i)) (y i) /
      Normal.main (b i) (√(rho*T i)) (x i)) l (𝓝 1) := by
  apply log_ratio_one (.of_forall fun _ => Normal.main_pos _ _ _)
    (.of_forall fun _ => Normal.main_pos _ _ _)
  have he := (gaussian_shift H.grow hx hy).add (H.cubic b hx (cancel_width H.grow hy))
  rw [add_zero] at he
  refine he.congr fun i => ?_
  simp only [Normal.main,log_mul (Normal.positive _).ne' (exp_pos _).ne',log_exp]
  ring

end ProductBr.Moderate
