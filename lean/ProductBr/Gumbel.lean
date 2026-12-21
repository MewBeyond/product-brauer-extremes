import ProductBr.TwoTails

noncomputable section
open Real Finset Filter Topology ProductBr.Extreme ProductBr.Moderate
namespace ProductBr

namespace Study

variable {d F : ℕ} (S : Study d F)

def skew (rho : ℝ) := cutoff S.M (rho*S.T)
def plain := fun (_ : Bool) => front S.M

end Study

namespace Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {rho : ℝ} (hr : 1/2 ≤ rho ∧ rho ≤ 1) (hm : Tendsto (fun i => (S i).M) l atTop)
include H hr hm

theorem expanded
    (hh : Tendsto (fun i => log (S i).M / width (S i).T ^ 2) l (𝓝 0)) :
    Calibration l (fun i => (S i).M) (fun i => (S i).T) rho
      (fun i => (S i).skew rho) (fun _ => 1) :=
  corrected hm H.index hr hh

theorem critical {g : ℝ}
    (hh : Tendsto (fun i => log (S i).M / sixth (S i).T ^ 2) l (𝓝 g)) :
    Calibration l (fun i => (S i).M) (fun i => (S i).T) rho
      (fun i => (S i).plain) (fun b => exp (Normal.cube b (√rho) (√(2*g)))) :=
  ordinary hm H.index hr hh

theorem corrected_gumbel (hh : Tendsto (fun i => log (S i).M / width (S i).T ^ 2) l (𝓝 0))
    (c : Label) (hc : density c = rho) (z : Bool → ℝ) :
    Tendsto (fun i => (S i).P.pr ((S i).band c (rho*(S i).T) ((S i).skew rho) z)) l
      (𝓝 (exp (-exp (-z true) - exp (-z false)))) := by
  simpa only [one_mul] using H.gumbel (H.expanded hr hm hh) c hc z

theorem plain_gumbel (hh : Tendsto (fun i => log (S i).M / sixth (S i).T ^ 2) l (𝓝 0))
    (c : Label) (hc : density c = rho) (z : Bool → ℝ) :
    Tendsto (fun i => (S i).P.pr ((S i).band c (rho*(S i).T) (S i).plain z)) l
      (𝓝 (exp (-exp (-z true) - exp (-z false)))) := by
  simpa [Normal.cube] using H.gumbel (H.critical hr hm hh) c hc z

end Regime

end ProductBr
