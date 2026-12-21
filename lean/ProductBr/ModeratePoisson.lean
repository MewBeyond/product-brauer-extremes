import ProductBr.ModeratePrice

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr.Moderate

variable {α : Type} {l : Filter α} {T r x y : α → ℝ} {rho : ℝ}

lemma Pace.shifted_tail (H : Pace l T r rho) (b : α → Bool) {z : α → ℝ} {a : ℝ}
    (hpos : ∀ᶠ i in l, 0 ≤ x i)
    (hx : Tendsto (fun i => x i / width (T i)) l (𝓝 0))
    (hz : Tendsto (fun i => z i / mesh (T i)) l (𝓝 a)) :
    Tendsto (fun i => tail (r i) (b i) (level (rho*T i) (b i) (x i) + z i) /
      Normal.main (b i) (√(rho*T i)) (x i)) l (𝓝 1) := by
  let w := fun i => argument (rho*T i) (r i) (b i) (x i) (z i)
  have he := H.shift b hx hz
  have hy : Tendsto (fun i => w i - x i) l (𝓝 0) := cancel_width H.grow he
  have hw : ∀ᶠ i in l, -1 ≤ w i := by
    filter_upwards [hpos,hy.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with i hi hj
    linarith
  have h1 := Normal.stirling_relative H.pad_top (H.tube hw (div_deviation H.grow hx hy)) b
  have h2 := ratio_chain (.of_forall fun i => Normal.main_pos (b i) (√(r i)) (w i)) h1
    (H.moved b hx he)
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [H.rate.pos] with i hi
  rw [Normal.prob_eq _ (sqrt_pos.mpr hi),sq_sqrt hi.le]
  simp only [w,argument,div_mul_cancel₀ _ (sqrt_pos.mpr hi).ne',add_sub_cancel]

variable {Q : α → ℕ} {C : ℝ}

lemma poisson (hq : Tendsto Q l atTop) (F : ℕ) (hc : 1 ≤ C)
    (hr : 1/2 ≤ rho ∧ rho ≤ 1) :
    Pace l (fun i => Time.scale (Q i))
      (fun i => mean (Q i) F C (depth (Time.scale (Q i))) rho) rho := by
  have h := valid hq
  have he := ratio_chain (h.diverge.eventually_gt_atTop 0)
    (h.mean_error F hc hr) (depth_ratio h.scale_top)
  rw [mul_one] at he
  exact ⟨h.scale_top,by linarith [hr.1],he⟩

lemma radius_ratio (hq : Tendsto Q l atTop) (d F : ℕ) (C : ℝ) :
    Tendsto (fun i => radius d F C (depth (Time.scale (Q i))) / mesh (Time.scale (Q i)))
      l (𝓝 (slope d C+1)) := by
  have h := valid hq
  have he := (h.cost_log C d F).add_const 1
  have h1 := depth_ratio h.scale_top
  have hh := he.mul h1
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [h.diverge.eventually_gt_atTop 0] with i hi
  rw [add_mul,div_mul_div_cancel₀ hi.ne',one_mul,radius,add_div]

end ProductBr.Moderate
