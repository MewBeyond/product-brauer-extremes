import ProductBr.Calibration

noncomputable section
open Real Finset Filter Topology ProductBr.Moderate ProductBr.Normal
namespace ProductBr.Extreme

variable {α : Type} {l : Filter α} {M T x : α → ℝ} {z rho : ℝ}

lemma simple_pace (ht : Tendsto T l atTop) (hr : 0 < rho) :
    Pace l T (fun i => rho*T i) rho :=
  ⟨ht,hr,by simp; exact tendsto_const_nhds⟩

lemma front_near (hm : Tendsto M l atTop) (ht : Tendsto T l atTop)
    (hh : Tendsto (fun i => log (M i)/width (T i)^2) l (𝓝 0)) (z : ℝ) :
    Tendsto (fun i => front (M i) z/width (T i)) l (𝓝 0) := by
  simpa using ratio_chain ((lead_top hm).eventually_gt_atTop 0) (front_rel hm z)
    (lead_fraction (width_rate ht).pos hh)

lemma adjustment (ht : Tendsto T l atTop) (hr : 0 < rho) (b : Bool)
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0)) :
    Tendsto (fun i => adjust (rho*T i) b (x i)) l (𝓝 0) := by
  have h := (((simple_pace ht hr).quadratic hx hx).const_mul (sign b)).div_const 6
  rw [mul_zero,zero_div] at h
  exact h.congr fun i => by unfold adjust; ring

lemma ordered (ht : Tendsto T l atTop) (hr : 0 < rho) (b : Bool)
    {y : α → ℝ} (h : ∀ᶠ i in l, y i < x i)
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0))
    (hy : Tendsto (fun i => y i / width (T i)) l (𝓝 0)) :
    ∀ᶠ i in l, y i + adjust (rho*T i) b (y i) < x i + adjust (rho*T i) b (x i) := by
  have H := simple_pace ht hr
  have he := (((H.inner hx).add (H.inner hy)).const_mul (sign b)).div_const 6
  rw [zero_add,mul_zero,zero_div] at he
  filter_upwards [h,he.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with i hi hj
  rw [← sub_pos]
  refine lt_of_lt_of_eq (mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj)) ?_
  unfold adjust
  ring

lemma offset_shift (M m z : ℝ) (b : Bool) :
    offset M (√m) (cutoff M m b z) b = front M z ^ 2/2 - log M + log (normC*lead M)
      + adjust m b (front M z) ^ 2/2 - (cube b (√m) (cutoff M m b z) - cube b (√m) (front M z)) := by
  unfold offset
  rw [cutoff]
  rw [show cube b (√m) (front M z) = front M z * adjust m b (front M z) by
    unfold cube adjust; ring]
  ring

end ProductBr.Extreme
