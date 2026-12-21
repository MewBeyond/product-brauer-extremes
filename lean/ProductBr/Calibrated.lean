import ProductBr.Adjustment

noncomputable section
open Real Finset Filter Topology ProductBr.Moderate ProductBr.Normal
namespace ProductBr.Extreme

variable {α : Type} {l : Filter α} {M T x : α → ℝ} {z rho : ℝ}

theorem corrected (hm : Tendsto M l atTop) (ht : Tendsto T l atTop)
    (hr : 1/2 ≤ rho ∧ rho ≤ 1)
    (hh : Tendsto (fun i => log (M i)/width (T i)^2) l (𝓝 0)) :
    Calibration l M T rho (fun i => cutoff (M i) (rho*T i)) (fun _ => 1) := by
  have h0 : 0 < rho := by linarith [hr.1]
  have hf := front_near hm ht hh
  have ha := fun b z => adjustment ht h0 b (hf z)
  have hcut (b : Bool) (z : ℝ) :
      Tendsto (fun i => cutoff (M i) (rho*T i) b z - front (M i) z) l (𝓝 0) := by
    simpa only [cutoff,add_sub_cancel_left] using ha b z
  refine ⟨hm,hr,fun _ => zero_lt_one,fun b z => (front_top hm z).atTop_add (ha b z),
    fun b z => div_deviation ht (hf z) (hcut b z),?_,?_⟩
  · intro b y z h
    exact ordered ht h0 b ((hm.eventually_gt_atTop 1).mono fun _ hi => front_lt hi h)
      (hf z) (hf y)
  intro b z
  have h1 := (front_rel hm z).add ((ha b z).div_atTop (lead_top hm))
  simp only [← add_div,add_zero] at h1
  have h2 := ((((fringe_small hm z).pow 2).div_const 2).const_add z).add
    (((ha b z).pow 2).div_const 2)
  have h3 := h2.sub ((simple_pace ht h0).cubic (fun _ => b) (hf z) (hcut b z))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,sub_zero] at h3
  rw [one_mul]
  refine intensity hm (x:=fun i => cutoff (M i) (rho*T i) b z) h1 ?_
  refine h3.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 1] with i hi
  rw [offset_shift,front_balance hi]

end ProductBr.Extreme
