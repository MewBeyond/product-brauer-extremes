import ProductBr.MainTails
import ProductBr.Cumulative

noncomputable section
open Real Finset Filter Topology ProductBr.Extreme ProductBr.Moderate
namespace ProductBr.Tower

variable (D : Tower) (H : D.Geometry) (G : D.Graphs)

def M (i : ℕ) : ℝ := Fintype.card (G i).E

variable {rho : ℝ} (hr : 1/2 ≤ rho ∧ rho ≤ 1)
  (hm : Tendsto (D.M G) atTop atTop)
include H hr hm

lemma corrected_levels (hh : Tendsto (fun i => log (D.M G i) / span (D.T i)) atTop (𝓝 0)) :
    Calibration atTop (D.M G) D.T rho
      (fun i => cutoff (D.M G i) (rho*D.T i)) (fun _ => 1) := by
  apply (D.uniform H G).expanded hr hm
  refine hh.congr' ?_
  filter_upwards [(D.uniform H G).index.eventually_gt_atTop 1] with i hi
  exact congrArg (fun y => log (D.M G i) / y) (width_eq hi).symm

lemma plain_levels {g : ℝ}
    (hh : Tendsto (fun i => log (D.M G i) / (D.T i)^(1/3:ℝ)) atTop (𝓝 g)) :
    Calibration atTop (D.M G) D.T rho (fun i _ => front (D.M G i))
      (fun b => exp (Normal.cube b (√rho) (√(2*g)))) := by
  apply (D.uniform H G).critical hr hm
  refine hh.congr' ?_
  filter_upwards [(D.uniform H G).index.eventually_gt_atTop 0] with i hi
  exact congrArg (fun y => log (D.M G i) / y) (third_eq hi).symm

theorem process (hh : Tendsto (fun i => log (D.M G i) / span (D.T i)) atTop (𝓝 0))
    (B : Finset Cut) (hd : ∀ j ∈ B, density j.kind = rho)
    (A : ℕ → (B → ℕ) → Prop) :
    Tendsto (fun i => (D.studies G i).P.pr (fun x => A i
        ((D.studies G i).counts rho (cutoff (D.M G i) (rho*D.T i)) (Cut.ray (D:=B)) x)) -
      ∑' k : B → ℕ, (∏ j, Poi.mass ((Cut.cell j).intensity (fun _ => 1)) (k j)) *
        bit (A i (Cut.accumulate k))) atTop (𝓝 0) :=
  (D.uniform H G).process_tv (D.corrected_levels H G hr hm hh) B hd A

theorem critical_process {g : ℝ}
    (hh : Tendsto (fun i => log (D.M G i) / (D.T i)^(1/3:ℝ)) atTop (𝓝 g))
    (B : Finset Cut) (hd : ∀ j ∈ B, density j.kind = rho)
    (A : ℕ → (B → ℕ) → Prop) :
    Tendsto (fun i => (D.studies G i).P.pr (fun x => A i
        ((D.studies G i).counts rho (fun _ => front (D.M G i)) (Cut.ray (D:=B)) x)) -
      ∑' k : B → ℕ, (∏ j, Poi.mass ((Cut.cell j).intensity
        (fun b => exp (Normal.cube b (√rho) (√(2*g))))) (k j)) *
        bit (A i (Cut.accumulate k))) atTop (𝓝 0) :=
  (D.uniform H G).process_tv (D.plain_levels H G hr hm hh) B hd A

end ProductBr.Tower
