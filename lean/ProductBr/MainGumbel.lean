import ProductBr.MainProcess

noncomputable section
open Real Filter Topology ProductBr.Extreme
namespace ProductBr.Tower

variable (D : Tower) (H : D.Geometry) (G : D.Graphs)
    (hm : Tendsto (D.M G) atTop atTop)
    (hh : Tendsto (fun i => log (D.M G i) / (D.T i)^(1/3:ℝ)) atTop (𝓝 0))

def pairCounts (z : Bool → ℝ) (i : ℕ) (x : (D.studies G i).sample) :=
  (D.studies G i).counts 1 (fun _ => front (D.M G i)) (Study.rays none z) x

include H hm hh

theorem two_counts (z : Bool → ℝ) (k : Bool → ℕ) :
    Tendsto (fun i => (D.studies G i).P.pr (fun x => D.pairCounts G z i x = k)) atTop
      (𝓝 (Poi.mass (exp (-z true)) (k true) * Poi.mass (exp (-z false)) (k false))) := by
  simpa only [pairCounts,Normal.cube,mul_zero,sqrt_zero,zero_pow (by decide : 3 ≠ 0),
    zero_div,exp_zero,one_mul] using
      (D.uniform H G).two_counts (D.plain_levels H G (rho:=1) (by norm_num) hm hh)
        none rfl z k

theorem gumbel (z : Bool → ℝ) :
    Tendsto (fun i => (D.studies G i).P.pr (fun x =>
      D.T i - √(D.T i)*front (D.M G i) (z false) ≤ (D.studies G i).minimum none x ∧
      (D.studies G i).minimum none x ≤ (D.studies G i).maximum none x ∧
      (D.studies G i).maximum none x ≤ D.T i + √(D.T i)*front (D.M G i) (z true))) atTop
      (𝓝 (exp (-exp (-z true) - exp (-z false)))) := by
  simpa only [Normal.cube,mul_zero,sqrt_zero,zero_pow (by decide : 3 ≠ 0),
    zero_div,exp_zero,one_mul] using
      (D.uniform H G).gumbel_window (D.plain_levels H G (rho:=1) (by norm_num) hm hh)
        none rfl z

end ProductBr.Tower
