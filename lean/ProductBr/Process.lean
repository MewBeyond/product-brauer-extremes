import ProductBr.Scheffe
import ProductBr.Gumbel

noncomputable section
open Real Finset Filter Topology ProductBr.Extreme
namespace ProductBr.Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {rho : ℝ} {t : α → Bool → ℝ → ℝ} {a : Bool → ℝ}
  (U : Calibration l (fun i => (S i).M) (fun i => (S i).T) rho t a)
  {κ : Type} [Fintype κ] [DecidableEq κ]
include H U

/-- Twice total variation on the full count vector of a fixed finite family
of disjoint marked intervals, including the unbounded last intervals. -/
theorem poisson_tv (B : κ → Bin) (hb : ∀ j, density (B j).kind = rho)
    (hd : Separated B) :
    Tendsto (fun i => ∑' k : κ → ℕ,
      |(S i).P.pr (fun x => (S i).counts rho (t i) B x = k) -
       ∏ j, Poi.mass ((B j).intensity a) (k j)|) l (𝓝 0) :=
  Falling.scheffe (p:=fun i k => (S i).P.pr (fun x => (S i).counts rho (t i) B x = k))
    (q:=Falling.joint (fun j => (B j).intensity a))
    (fun i _ => (S i).P.pr_nn _)
    (Falling.joint_nn (fun j => (Bin.positive a U.pos (B j)).le))
    (fun i => Falling.push_total (S i).P ((S i).counts rho (t i) B))
    (Falling.normalized (fun j => (Bin.positive a U.pos (B j)).le))
    (H.poisson_bins U B hb hd)

end ProductBr.Regime
