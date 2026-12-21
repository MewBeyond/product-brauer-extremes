import ProductBr.Intensity

noncomputable section
open Real Finset Filter Topology ProductBr.Moderate ProductBr.Normal
namespace ProductBr.Extreme

/-- A common interface for the ordinary and skewness-corrected thresholds. -/
structure Calibration {α : Type} (l : Filter α) (M T : α → ℝ) (rho : ℝ)
    (t : α → Bool → ℝ → ℝ) (a : Bool → ℝ) : Prop where
  size : Tendsto M l atTop
  density : 1/2 ≤ rho ∧ rho ≤ 1
  pos (b : Bool) : 0 < a b
  big (b : Bool) (z : ℝ) : Tendsto (fun i => t i b z) l atTop
  small (b : Bool) (z : ℝ) : Tendsto (fun i => t i b z / width (T i)) l (𝓝 0)
  mono (b : Bool) {y z : ℝ} : y < z → ∀ᶠ i in l, t i b y < t i b z
  limit (b : Bool) (z : ℝ) :
    Tendsto (fun i => M i * Normal.main b (√(rho*T i)) (t i b z)) l (𝓝 (a b * exp (-z)))

variable {α : Type} {l : Filter α} {M T x : α → ℝ} {z rho : ℝ}

lemma front_lt {y z M : ℝ} (h : 1 < M) (hy : y < z) : front M y < front M z :=
  add_lt_add_left (div_lt_div_of_pos_right (sub_lt_sub_right hy _) (lead_pos h)) _

variable (hm : Tendsto M l atTop) (ht : Tendsto T l atTop) (hr : 1/2 ≤ rho ∧ rho ≤ 1)
include hm ht hr

theorem ordinary {g : ℝ} (hh : Tendsto (fun i => log (M i)/sixth (T i)^2) l (𝓝 g)) :
    Calibration l M T rho (fun i _ => front (M i))
      (fun b => exp (cube b (√rho) (√(2*g)))) := by
  have hf : ∀ z, Tendsto (fun i => front (M i) z / sixth (T i)) l (𝓝 (√(2*g))) := by
    intro z
    simpa only [one_mul] using ratio_chain ((lead_top hm).eventually_gt_atTop 0)
      (front_rel hm z) (lead_fraction (.of_forall fun _ => sixth_pos _) hh)
  refine ⟨hm,hr,fun _ => exp_pos _,fun _ z => front_top hm z,fun _ z => within ht (hf z),
    fun _ _ _ h => (hm.eventually_gt_atTop 1).mono fun _ hi => front_lt hi h,?_⟩
  intro b z
  have he := (((fringe_small hm z).pow 2).div_const 2).const_add z
  have h := he.sub (cube_limit ht (by linarith [hr.1] : 0 < rho) b (hf z))
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at h
  rw [← exp_add,show cube b (√rho) (√(2*g)) + -z = -(z-cube b (√rho) (√(2*g))) by ring]
  refine intensity hm (front_rel hm z) ?_
  refine h.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 1] with i hi
  rw [offset,front_balance hi]

end ProductBr.Extreme
