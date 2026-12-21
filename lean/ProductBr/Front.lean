import ProductBr.NormalRange

noncomputable section
open Real Finset Filter Topology ProductBr.Moderate ProductBr.Normal
namespace ProductBr.Extreme

def lead (M : ℝ) := √(2*log M)
def fringe (M z : ℝ) := (z - (log (log M)+log (4*π))/2)/lead M
def front (M z : ℝ) := lead M + fringe M z
def adjust (m : ℝ) (b : Bool) (x : ℝ) := sign b*x^2/(6*√m)
def cutoff (M m : ℝ) (b : Bool) (z : ℝ) := front M z + adjust m b (front M z)

lemma lead_pos {M : ℝ} (h : 1 < M) : 0 < lead M := sqrt_pos.mpr (mul_pos two_pos (log_pos h))

lemma log_constant {M : ℝ} (h : 1 < M) :
    log (normC * lead M) = (log (log M) + log (4*π))/2 := by
  have hp := log_pos h
  rw [normC,lead,← sqrt_mul (by positivity),log_sqrt (by positivity),
    show 2*π * (2*log M) = log M * (4*π) by ring,log_mul hp.ne' (by positivity)]

lemma front_balance {M : ℝ} (h : 1 < M) (z : ℝ) :
    front M z ^ 2/2 - log M + log (normC * lead M) = z + fringe M z ^ 2/2 := by
  have h1 : lead M ^ 2 = 2*log M := sq_sqrt (mul_nonneg zero_le_two (log_pos h).le)
  have h2 : fringe M z * lead M = z - (log (log M)+log (4*π))/2 :=
    div_mul_cancel₀ _ (lead_pos h).ne'
  rw [log_constant h,front]
  linarith

variable {α : Type} {l : Filter α} {M T x : α → ℝ} {z rho : ℝ}
variable (hm : Tendsto M l atTop)
include hm

lemma lead_top : Tendsto (fun i => lead (M i)) l atTop :=
  sqrt_huge ((tendsto_log_atTop.comp hm).const_mul_atTop two_pos)

lemma fringe_small (z : ℝ) : Tendsto (fun i => fringe (M i) z) l (𝓝 0) := by
  have hl := tendsto_log_atTop.comp hm
  have h0 := lead_top hm
  have h1 := ((Rate.const (tendsto_log_atTop.comp hl) two_pos).mul (Rate.power hl)).root
  have h2 := (Rate.logarithm hl).less h1 (tendsto_log_atTop.comp hl) (by norm_num)
  have h3 := ((tendsto_const_nhds (x:=z)).div_atTop h0).sub ((h2.add
    ((tendsto_const_nhds (x:=log (4*π))).div_atTop h0)).div_const 2)
  simp only [add_zero,zero_div,sub_zero] at h3
  refine h3.congr fun i => ?_
  simp only [Function.comp_apply,fringe,lead]
  ring

lemma front_top (z : ℝ) : Tendsto (fun i => front (M i) z) l atTop :=
  (lead_top hm).atTop_add (fringe_small hm z)

lemma front_rel (z : ℝ) :
    Tendsto (fun i => front (M i) z / lead (M i)) l (𝓝 1) := by
  have h := ((fringe_small hm z).div_atTop (lead_top hm)).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [(lead_top hm).eventually_gt_atTop 0] with i hi
  rw [front,add_div,div_self hi.ne']

end ProductBr.Extreme
