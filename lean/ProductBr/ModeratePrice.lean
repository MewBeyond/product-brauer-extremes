import ProductBr.CubicShift

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr.Moderate

variable {α : Type} {l : Filter α} {T r x y : α → ℝ} {rho : ℝ}

lemma gaussian_rate (ht : Tendsto T l atTop)
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0)) :
    Tendsto (fun i => log (Normal.bar (x i))/width (T i)^2) l (𝓝 0) := by
  have h0 := (tendsto_const_nhds (x:=log (Normal.bar 0))).div_atTop
    (((width_rate ht).pow 2).huge (tendsto_log_atTop.comp ht) (by norm_num))
  have h1 := ((((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (width_top ht)).add
    hx.abs).mul hx.abs).const_mul 4
  simp only [abs_zero,mul_zero] at h1
  have h2 : Tendsto (fun i => (log (Normal.bar (x i))-log (Normal.bar 0))/width (T i)^2)
      l (𝓝 0) := by
    refine squeeze_zero h1 ?_
    filter_upwards [(width_rate ht).pos] with i hi
    rw [abs_div,abs_of_pos (pow_pos hi 2),abs_div,abs_of_pos hi]
    have h := Normal.log_modulus 0 (x i)
    rw [sub_zero,abs_zero,add_zero] at h
    exact (div_le_div_of_nonneg_right h (sq_nonneg _)).trans (le_of_eq (by ring))
  simpa only [← add_div,sub_add_cancel,add_zero] using h2.add h0

lemma Pace.cube_rate (H : Pace l T r rho) (b : α → Bool)
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0)) :
    Tendsto (fun i => Normal.cube (b i) (√(r i)) (x i)/width (T i)^2) l (𝓝 0) := by
  have h := (((hx.pow 2).mul (H.inner hx)).div_const 6)
  rw [mul_zero,zero_div] at h
  exact (with_sign b h).congr fun i => by unfold Normal.cube; ring

lemma Pace.main_rate (H : Pace l T r rho) (b : α → Bool)
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0)) :
    Rate l (fun i => weight (depth (T i))) (fun i => Normal.main (b i) (√(r i)) (x i)) 0 := by
  refine ⟨.of_forall fun _ => Normal.main_pos _ _ _,?_⟩
  have h := ((gaussian_rate H.grow hx).add (H.cube_rate b hx)).div (scale_ratio H.grow)
    (by norm_num)
  rw [add_zero,zero_div] at h
  refine h.congr' ?_
  filter_upwards [(width_rate H.grow).pos] with i hi
  simp only [Pi.div_apply,Normal.main,log_mul (Normal.positive _).ne' (exp_pos _).ne',log_exp]
  field_simp

end ProductBr.Moderate
