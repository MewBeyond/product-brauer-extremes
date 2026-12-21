import ProductBr.Front

noncomputable section
open Real Finset Filter Topology ProductBr.Moderate ProductBr.Normal
namespace ProductBr.Extreme

variable {α : Type} {l : Filter α} {M T x : α → ℝ} {z rho : ℝ}

lemma mills_equiv (hx : Tendsto x l atTop) :
    Tendsto (fun i => bar (x i) / (phi (x i) / x i)) l (𝓝 1) := by
  have h := ((tendsto_inv_atTop_zero.comp hx).div_atTop hx).const_add 1
  rw [add_zero] at h
  have h1 := h.inv₀ one_ne_zero
  rw [inv_one] at h1
  refine squeeze_one h1 tendsto_const_nhds ?_
  filter_upwards [hx.eventually_gt_atTop 0] with i hi
  have hp := phi_pos (x i)
  rw [le_div_iff₀ (div_pos hp hi),div_le_one (div_pos hp hi)]
  refine ⟨le_trans (le_of_eq ?_) (mills_lower hi),mills_upper hi⟩
  simp only [Function.comp_apply]
  field_simp

def offset (M t x : ℝ) (b : Bool) := x^2/2 - log M + log (normC*lead M) - cube b t x

lemma scale_identity {M x : ℝ} (hm : 1 < M) (hx : 0 < x) (t : ℝ) (b : Bool) :
    M * Normal.main b t x = bar x/(phi x/x) * (lead M/x) * exp (-offset M t x b) := by
  have hp := lead_pos hm
  have hc := constant_pos
  have h : -offset M t x b = -x^2/2 + log M - log (normC*lead M) + cube b t x := by
    unfold offset; ring
  rw [h,exp_add,exp_sub,exp_add,exp_log (by linarith),exp_log (mul_pos hc hp),
    Normal.main,phi]
  field_simp

/-- The Gaussian density, the lattice correction and the edge count are
combined before passing to the limit. -/
theorem intensity {t : α → ℝ} {b : α → Bool}
    (hm : Tendsto M l atTop) (hx : Tendsto (fun i => x i/lead (M i)) l (𝓝 1))
    (he : Tendsto (fun i => offset (M i) (t i) (x i) (b i)) l (𝓝 z)) :
    Tendsto (fun i => M i * Normal.main (b i) (t i) (x i)) l (𝓝 (exp (-z))) := by
  have hx' : Tendsto x l atTop := by
    refine (hx.pos_mul_atTop zero_lt_one (lead_top hm)).congr' ?_
    filter_upwards [(lead_top hm).eventually_gt_atTop 0] with i hi
    rw [div_mul_cancel₀ _ hi.ne']
  have h := ((mills_equiv hx').mul (hx.inv₀ one_ne_zero)).mul he.neg.rexp
  simp only [inv_one,one_mul,inv_div] at h
  refine h.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 1,hx'.eventually_gt_atTop 0] with i hi hj
  exact (scale_identity hi hj _ _).symm

lemma lead_fraction {w : α → ℝ} {g : ℝ} (hpos : ∀ᶠ i in l, 0 < w i)
    (hh : Tendsto (fun i => log (M i)/w i^2) l (𝓝 g)) :
    Tendsto (fun i => lead (M i)/w i) l (𝓝 (√(2*g))) := by
  refine ((hh.const_mul 2).sqrt).congr' ?_
  filter_upwards [hpos] with i hi
  rw [← mul_div_assoc,sqrt_div' _ (sq_nonneg (w i)),sqrt_sq hi.le,lead]

end ProductBr.Extreme
