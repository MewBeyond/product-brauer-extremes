import ProductBr.LocalBounds

noncomputable section
open Real
namespace ProductBr.Normal

def residual (p : ℝ) := 4*(1+p^3)*exp (-p)

namespace Tube
variable {p t x : ℝ} (H : Tube p t x)
include H

lemma separation {h : ℝ} (hl : p-1 ≤ h) :
    -(x+h)^2/2 ≤ -x^2/2 + -p := by
  have hp := H.hp
  have hz : 0 ≤ h := by linarith
  nlinarith [mul_le_mul_of_nonneg_right H.low hz, mul_nonneg
    (show 0 ≤ h-6 by linarith) hz]

lemma phi_bound {h : ℝ} (hl : p-1 ≤ h) :
    phi (x+h) ≤ residual p * bar x := by
  have he : phi (x+h) ≤ phi x * exp (-p) := by
    rw [phi,phi,div_mul_eq_mul_div,← exp_add]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (H.separation hl)) constant_pos.le
  have hh : phi x ≤ 4*(1+p^3)*bar x :=
    (div_le_iff₀ (positive _)).mp ((hazard x).trans (by linarith [H.center]))
  exact he.trans ((mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq
    (by unfold residual; ring))

lemma normal_rest :
    bar (x+p-1/t) ≤ residual p * bar x := by
  have hy : 1 ≤ x+p-1/t := by linarith [H.hp,H.low,H.small]
  refine (mills_upper (zero_lt_one.trans_le hy)).trans
    ((div_le_self (phi_pos _).le hy).trans ?_)
  rw [add_sub_assoc]
  exact H.phi_bound (by linarith [H.small])

lemma poisson_rest (b : Bool) :
    prob b t (x+p) ≤ normC * residual p * exp (slack p) * (bar x * exp (cube b t x)) := by
  have hc := constant_pos
  have he := H.phi_bound (h:=p) (by linarith)
  rw [phi,div_le_iff₀ hc] at he
  refine (H.upper_exp b).trans ?_
  rw [exp_add,exp_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (exp_pos _).le) (exp_pos _).le).trans_eq (by ring)

lemma step_upper :
    bar (x-1/t) ≤ exp (slack p) * bar x := by
  rw [← div_le_iff₀ (positive _),← log_le_log_iff
    (div_pos (positive _) (positive _)) (exp_pos _),log_div
      (positive _).ne' (positive _).ne',log_exp]
  exact H.log_step

end Tube

end ProductBr.Normal
