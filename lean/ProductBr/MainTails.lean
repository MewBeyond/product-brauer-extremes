import ProductBr.Tower
import ProductBr.Boundary
import ProductBr.Selected
import ProductBr.ExtremeInterval

noncomputable section
open Real Finset Filter Topology ProductBr.Moderate
namespace ProductBr.Tower

variable (D : Tower)

def T (i : ℕ) := log (log (D.base.Q i))

variable (H : D.Geometry) (G : D.Graphs) {κ : Type} [Fintype κ] [DecidableEq κ]
  {rho : ℝ} (B : ∀ i, Columns κ (G i).E rho) (hr : 1/2 ≤ rho ∧ rho ≤ 1)

include H hr

theorem tails (b : ℕ → κ → Bool) (x : ℕ → κ → ℝ)
    (hx : ∀ j, ∀ᶠ i in atTop, 0 ≤ x i j)
    (hu : ∀ j, Tendsto (fun i => x i j / √(span (D.T i))) atTop (𝓝 0)) :
    Tendsto (fun i => (D.studies G i).P.pr (fun y => ∀ j,
      x i j * √(rho*D.T i) < sign (b i j) *
        ((D.studies G i).W ((B i).kind j) ((B i).edge j) y - rho*D.T i)) /
      ∏ j, (Normal.bar (x i j) * exp (sign (b i j) * x i j ^ 3 / (6 * √(rho*D.T i)))))
        atTop (𝓝 1) := by
  have U := D.uniform H G
  apply U.joint_tails B hr b x hx
  intro j
  refine (hu j).congr' ?_
  filter_upwards [U.index.eventually_gt_atTop 1] with i hi
  exact congrArg (fun z => x i j / z) (width_root hi).symm

theorem gaussian (b : ℕ → κ → Bool) (x : ℕ → κ → ℝ)
    (hx : ∀ j, ∀ᶠ i in atTop, 0 ≤ x i j)
    (hu : ∀ j, Tendsto (fun i => x i j / (D.T i) ^ (1/6:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (D.studies G i).P.pr (fun y => ∀ j,
      x i j * √(rho*D.T i) < sign (b i j) *
        ((D.studies G i).W ((B i).kind j) ((B i).edge j) y - rho*D.T i)) /
      ∏ j, Normal.bar (x i j)) atTop (𝓝 1) := by
  have U := D.uniform H G
  apply U.gaussian_tails B hr b x hx
  intro j
  refine (hu j).congr' ?_
  filter_upwards [U.index.eventually_gt_atTop 0] with i hi
  exact congrArg (fun z => x i j / z) (sixth_eq hi).symm

theorem gaussian_cdf (x : κ → ℝ) :
    Tendsto (fun i => (D.studies G i).P.pr (fun y => ∀ j,
      ((D.studies G i).W ((B i).kind j) ((B i).edge j) y - rho*D.T i) /
        √(rho*D.T i) ≤ x j)) atTop (𝓝 (∏ j, Normal.cdf (x j))) :=
  (D.uniform H G).joint_gaussian B hr x

omit hr in
theorem totals (e : ∀ i, κ ↪ (G i).E) (b : ℕ → κ → Bool) (x : ℕ → κ → ℝ)
    (hx : ∀ j, ∀ᶠ i in atTop, 0 ≤ x i j)
    (hu : ∀ j, Tendsto (fun i => x i j / (D.T i) ^ (1/6:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (D.studies G i).P.pr (fun y => ∀ j,
      x i j * √(D.T i) < sign (b i j) *
        ((((D.studies G i).B (e i j) y).primeFactors.card:ℝ) - D.T i)) /
      ∏ j, Normal.bar (x i j)) atTop (𝓝 1) := by
  simpa only [one_mul,Columns.totals,Study.W_total] using D.gaussian H G
    (fun i => Columns.totals (e i)) (by norm_num) b x hx hu

omit hr in
theorem colors (e : ∀ i, κ ↪ (G i).E) (b : ℕ → κ × Bool → Bool) (x : ℕ → κ × Bool → ℝ)
    (hx : ∀ j, ∀ᶠ i in atTop, 0 ≤ x i j)
    (hu : ∀ j, Tendsto (fun i => x i j / (D.T i) ^ (1/6:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => (D.studies G i).P.pr (fun y => ∀ j : κ × Bool,
      x i j * √(D.T i / 2) < sign (b i j) *
        ((D.studies G i).W (some j.2) (e i j.1) y - D.T i / 2)) /
      ∏ j, Normal.bar (x i j)) atTop (𝓝 1) := by
  simpa only [one_div,inv_mul_eq_div,Columns.colored] using D.gaussian H G
    (fun i => Columns.colored (e i)) (by norm_num) b x hx hu

end ProductBr.Tower
