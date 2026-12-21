import ProductBr.RareBins

noncomputable section
open Real Finset Filter Topology ProductBr.Extreme
namespace ProductBr

namespace Study

variable {d F : ℕ} (S : Study d F)

def inBin (rho : ℝ) (t : Bool → ℝ → ℝ) (A : Bin) (x : S.sample) (e : S.E) :=
  A.contains (rho*S.T) t (S.W A.kind e x)

open scoped Classical in
def counts {κ : Type} (rho : ℝ) (t : Bool → ℝ → ℝ) (B : κ → Bin) (x : S.sample) (j : κ) :=
  (univ.filter (S.inBin rho t (B j) x)).card

end Study

namespace Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {rho : ℝ} {t : α → Bool → ℝ → ℝ} {a : Bool → ℝ}
  (U : Calibration l (fun i => (S i).M) (fun i => (S i).T) rho t a)
  {κ : Type} [Fintype κ] [DecidableEq κ]
include H U

theorem factorial (B : κ → Bin) (hb : ∀ j, density (B j).kind = rho) (hd : Separated B) :
    Falling.Mixed l (fun i => (S i).P) (fun i => (S i).counts rho (t i) B)
      (fun j => (B j).intensity a) := by
  refine Falling.allocation (P:=fun i => (S i).P) (v:=fun j => (B j).intensity a)
    (fun j => (B j).kind) (fun i x j e => (S i).inBin rho (t i) (B j) x e)
    U.size ?_ (H.occupied U B hb)
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (U.disjoint hd j))]
    with i hi x j k e he hj hk
  unfold Study.inBin at hj hk
  change (B j).kind = (B k).kind at he
  rw [he] at hj
  exact hi j k _ _ he hj hk

theorem poisson_bins (B : κ → Bin) (hb : ∀ j, density (B j).kind = rho)
    (hd : Separated B) (k : κ → ℕ) :
    Tendsto (fun i => (S i).P.pr (fun x => (S i).counts rho (t i) B x = k)) l
      (𝓝 (∏ j, Poi.mass ((B j).intensity a) (k j))) :=
  (H.factorial U B hb hd).inversion k

end Regime

end ProductBr
