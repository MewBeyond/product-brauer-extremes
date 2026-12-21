import ProductBr.ScaleEvents

noncomputable section
open Real Finset Filter Topology ProductBr.Extreme
namespace ProductBr.Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {rho : ℝ} {t : α → Bool → ℝ → ℝ} {a : Bool → ℝ}
  (U : Calibration l (fun i => (S i).M) (fun i => (S i).T) rho t a)
  {κ : Type} [Fintype κ] [DecidableEq κ]
include H U

theorem rare_bins (B : κ → Bin) (hb : ∀ j, density (B j).kind = rho)
    (f : ∀ i, Falling.Choice (fun j => (B j).kind) (S i).E) :
    Tendsto (fun i => (S i).M ^ Fintype.card κ * (S i).P.pr (fun x => ∀ j,
      (B j).contains (rho*(S i).T) (t i) ((S i).W (B j).kind ((f i).val j) x))) l
      (𝓝 (∏ j, (B j).intensity a)) := by
  let C : ∀ i, Columns κ (S i).E rho := fun i =>
    ⟨(f i).val,fun j => (B j).kind,hb,(f i).property⟩
  refine differences (fun i => (S i).P) (fun i => (S i).M ^ Fintype.card κ)
    (fun j => (B j).coef) (fun j b => a (B j).side * exp (-(B j).point b))
    (fun i x j b => crosses (rho*(S i).T) ((S i).values (C i) x j)
      (B j).side (t i (B j).side ((B j).point b)))
    (fun i x j => (B j).contains (rho*(S i).T) (t i) ((S i).values (C i) x j)) ?_ ?_
  · filter_upwards [eventually_all.mpr (fun j => U.split (B j))] with i hi x j
    exact hi j _ _
  exact fun f => H.rare_columns U C (fun j => (B j).side) (fun j => (B j).point (f j))

theorem occupied (B : κ → Bin) (hb : ∀ j, density (B j).kind = rho)
    (k : κ → ℕ) :
    Tendsto (fun f =>
      (S f.1).M ^ Fintype.card (Falling.Slots k) *
      (S f.1).P.pr (fun x => ∀ j : Falling.Slots k, (B j.1).contains
        (rho*(S f.1).T) (t f.1) ((S f.1).W (B j.1).kind (f.2.val j) x)))
      (fiber l (fun i => Falling.plan (fun j => (B j).kind) (E:=(S i).E) k))
      (𝓝 (∏ j : Falling.Slots k, (B j.1).intensity a)) := by
  let J := fun i => Falling.plan (fun j => (B j).kind) (E:=(S i).E) k
  have h := fiber_proj l J
  exact (H.pull h).rare_bins (U.pull h) (fun j : Falling.Slots k => B j.1)
    (fun j => hb j.1) (fun f : Σ i, J i => f.2)

end ProductBr.Regime
