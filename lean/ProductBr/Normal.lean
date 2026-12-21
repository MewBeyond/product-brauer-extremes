import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open Real MeasureTheory Filter Topology
namespace ProductBr.Normal

def normC := √(2*π)
def phi (x : ℝ) := exp (-x^2/2) / normC
def bar (x : ℝ) := (normC / 2 - ∫ t in (0:ℝ)..x, exp (-(1/2)*t^2)) / normC

lemma constant_pos : 0 < normC := by unfold normC; positivity
lemma phi_pos (x : ℝ) : 0 < phi x := div_pos (exp_pos _) constant_pos

@[simp] lemma bar_zero : bar 0 = 1/2 := by
  rw [bar,intervalIntegral.integral_same,sub_zero]; field_simp [constant_pos.ne']

lemma phi_deriv (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).div_const normC
  convert h using 1
  simp only [phi,Pi.neg_apply,Pi.pow_apply]; ring

lemma bar_deriv (x : ℝ) : HasDerivAt bar (-phi x) x := by
  have hc : Continuous (fun t : ℝ => exp (-(1/2)*t^2)) := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=x)
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  convert (h.const_sub (normC / 2)).div_const normC using 1
  unfold phi; ring_nf

theorem bar_limit : Tendsto bar atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).integrableOn
    (tendsto_id (α:=ℝ) (x:=atTop))
  rw [integral_gaussian_Ioi, show π / (1/2) = 2*π by ring] at h
  simpa only [id_eq,normC,sub_self,zero_div] using
    (tendsto_const_nhds (x:=normC/2) |>.sub h).div_const normC

theorem phi_limit : Tendsto phi atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => -(x^2)/2) atTop atBot := by
    simpa only [neg_div,Function.comp_def] using tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (n:=2)
      (by decide : 2 ≠ 0)).atTop_div_const (by norm_num : (0:ℝ)<2))
  simpa only [zero_div,phi] using (Real.tendsto_exp_atBot.comp h).div_const normC

lemma down : Antitone bar :=
  antitone_of_hasDerivAt_nonpos bar_deriv (fun x => neg_nonpos.mpr (phi_pos x).le)

end ProductBr.Normal
