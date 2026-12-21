import ProductBr.ModeratePoisson

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr.Moderate

def sixth (t : ℝ) := exp (log t / 6)

lemma sixth_pos (t : ℝ) : 0 < sixth t := exp_pos _

lemma sixth_cube {t : ℝ} (h : 0 < t) : sixth t ^ 3 = √t := by
  rw [sixth, ← exp_nat_mul,← exp_log (sqrt_pos.mpr h), log_sqrt h.le]
  congr 1
  push_cast
  ring

lemma scale_eq {t : ℝ} (h : 0 < t) :
    width t = sixth t * exp ((1/3)*log (log t)) := by
  rw [width,← sixth_cube h,sixth,mesh,← exp_nat_mul,← exp_add,← exp_sub]
  congr 1
  push_cast
  ring

variable {α : Type} {l : Filter α} {T r x y : α → ℝ} {rho : ℝ}

lemma margin (ht : Tendsto T l atTop) :
    Tendsto (fun i => sixth (T i) / width (T i)) l (𝓝 0) := by
  have hl := tendsto_log_atTop.comp ht
  have h := (Rate.lin_exp (tendsto_log_atTop.comp hl) (1/3)).huge
    (tendsto_log_atTop.comp hl) (by norm_num)
  refine (tendsto_inv_atTop_zero.comp h).congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  rw [scale_eq hi]
  simp only [Function.comp_apply]
  have hn := sixth_pos (T i)
  field_simp

lemma cube_limit (ht : Tendsto T l atTop) (hr : 0 < rho) {a : ℝ} (b : Bool)
    (hx : Tendsto (fun i => x i / sixth (T i)) l (𝓝 a)) :
    Tendsto (fun i => Normal.cube b (√(rho*T i)) (x i)) l
      (𝓝 (Normal.cube b (√rho) a)) := by
  refine (((hx.pow 3).const_mul (sign b)).div_const (6*√rho)).congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  rw [div_pow,sixth_cube hi,Normal.cube,sqrt_mul hr.le]
  ring

lemma cube_small (ht : Tendsto T l atTop) (hr : 0 < rho) (b : α → Bool)
    (hx : Tendsto (fun i => x i / sixth (T i)) l (𝓝 0)) :
    Tendsto (fun i => Normal.cube (b i) (√(rho*T i)) (x i)) l (𝓝 0) := by
  have h := cube_limit ht hr true hx
  simp only [Normal.cube,show sign true = 1 by rfl,one_mul,zero_pow (by decide : 3 ≠ 0),zero_div] at h
  exact (with_sign b h).congr fun i => by unfold Normal.cube; ring

lemma within (ht : Tendsto T l atTop) {a : ℝ}
    (hx : Tendsto (fun i => x i / sixth (T i)) l (𝓝 a)) :
    Tendsto (fun i => x i / width (T i)) l (𝓝 0) := by
  simpa only [mul_zero] using ratio_chain (.of_forall fun _ => sixth_pos _) hx (margin ht)

end ProductBr.Moderate
