import ProductBr.Normal
import ProductBr.Entropy
import ProductBr.Poisson
import Mathlib.Analysis.SpecialFunctions.Stirling

noncomputable section
open Real Filter Topology
namespace ProductBr.Normal

def drift (n : ℕ) := log (Stirling.stirlingSeq n) - log π/2

theorem drift_zero : Tendsto drift atTop (𝓝 0) := by
  have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  rw [log_sqrt pi_pos.le] at ht
  exact (sub_self (log π/2)) ▸ ht.sub_const (log π/2)

lemma log_norm : log normC = (log 2 + log π)/2 := by
  rw [normC,log_sqrt (by positivity),log_mul (by norm_num) pi_pos.ne']

theorem factorial {n : ℕ} (hn : 0 < n) :
    log n.factorial = drift n + log normC + log n/2 + n*(log n - 1) := by
  have hn' : (0:ℝ) < n := by positivity
  rw [drift,Stirling.stirlingSeq,log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_sqrt (by positivity),log_pow,
    log_div hn'.ne' (exp_pos _).ne',log_exp,log_mul (by norm_num) hn'.ne',log_norm]
  ring

theorem stirling_mass {n : ℕ} {r : ℝ} (hr : 0 < r) (hn : 0 < n) :
    log (Poi.mass r n) =
      -r * rate (n/r) - log normC - log n/2 - drift n := by
  have hn' : (0:ℝ) < n := by positivity
  rw [Poi.mass,log_mul (by positivity) (by positivity),log_exp,
    log_div (by positivity) (by positivity),log_pow,factorial hn,rate,log_div hn'.ne' hr.ne']
  field_simp
  ring

theorem phi_log (x : ℝ) : log (phi x) = -x^2/2 - log normC :=
  by rw [phi,log_div (exp_pos _).ne' constant_pos.ne',log_exp]

end ProductBr.Normal
