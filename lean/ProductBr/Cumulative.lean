import ProductBr.CutPartition
import ProductBr.TestTV

noncomputable section
open Finset Real Filter Topology ProductBr.Extreme
namespace ProductBr.Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {rho : ℝ} {t : α → Bool → ℝ → ℝ} {a : Bool → ℝ}
  (U : Calibration l (fun i => (S i).M) (fun i => (S i).T) rho t a)
  (D : Finset Cut)

include U

lemma cumulative :
    ∀ᶠ r in l, ∀ x : (S r).sample,
      (S r).counts rho (t r) (Cut.ray (D:=D)) x =
        Cut.accumulate ((S r).counts rho (t r) (Cut.cell (D:=D)) x) := by
  classical
  filter_upwards [eventually_all.mpr (fun j : D => Cut.partition U j)] with r h x
  funext i
  simp only [Study.counts,card_filter,Cut.accumulate,Study.inBin]
  rw [sum_comm (s:=Cut.suffix i)]
  exact sum_congr rfl fun e _ => h i _ (fun k => (S r).W k e x)

include H

/-- Total variation for all exceedance levels, expressed by arbitrary
moving tests. The comparison law sums independent increments. -/
theorem process_tv (hd : ∀ i ∈ D, density i.kind = rho)
    (A : α → (D → ℕ) → Prop) :
    Tendsto (fun r => (S r).P.pr (fun x =>
        A r ((S r).counts rho (t r) (Cut.ray (D:=D)) x)) -
      ∑' k : D → ℕ, (∏ j, Poi.mass ((Cut.cell j).intensity a) (k j)) *
        bit (A r (Cut.accumulate k))) l (𝓝 0) := by
  let B := Cut.cell (D:=D)
  have hc : ∀ i : D, density (B i).kind = rho := fun i => hd _ i.property
  have hp := fun j : D => (Bin.positive a U.pos (B j)).le
  refine squeeze_zero_norm' ?_ (H.poisson_tv U B hc (Cut.disjoint D))
  filter_upwards [cumulative U D] with r hr
  rw [Real.norm_eq_abs]
  simp_rw [hr]
  exact Falling.event_le (S r).P ((S r).counts rho (t r) B) (Falling.joint_nn hp)
    (Falling.normalized hp) (fun k => A r (Cut.accumulate k))

end ProductBr.Regime
