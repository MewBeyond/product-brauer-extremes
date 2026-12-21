import ProductBr.LowLimit

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {β : ℝ} (G : Rate l (fun i => (S i).T) (fun i => (S i).M) β) (hb : 0 < β) (c : Label)
include H
include G hb

theorem simultaneous (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun i => (S i).P.pr (fun x => ∀ c : Label,
      |(S i).maximum c x / (density c*(S i).T) - highRoot (β/density c)| < ε ∧
      |(S i).minimum c x / (density c*(S i).T) - lowRoot (β/density c)| < ε)) l (𝓝 1) := by
  let A := fun c i (x : (S i).sample) =>
    ε ≤ |(S i).maximum c x / (density c*(S i).T) - highRoot (β/density c)| ∨
    ε ≤ |(S i).minimum c x / (density c*(S i).T) - lowRoot (β/density c)|
  have h := finite_union (D:=A) (fun c =>
    (H.maximum G hb c ε he).or (H.minimum G hb c ε he))
  refine h.negate.congr fun i => ?_
  exact (S i).P.pr_cong fun x => by simp [A,not_or]

/-- Specialization to the unmarked prime divisor count. -/
theorem unmarked :
    ProbLimit l (fun i => (S i).P) (fun i x => (S i).maximum none x / (S i).T)
      (highRoot β) ∧
    ProbLimit l (fun i => (S i).P) (fun i x => (S i).minimum none x / (S i).T)
      (lowRoot β) := by
  simpa only [density,one_mul,div_one] using And.intro (H.maximum G hb none) (H.minimum G hb none)

end ProductBr.Regime
