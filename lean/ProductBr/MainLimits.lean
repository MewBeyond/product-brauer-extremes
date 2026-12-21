import ProductBr.MainProcess

noncomputable section
open Real Filter Topology
namespace ProductBr.Tower

variable (D : Tower) (H : D.Geometry) (G : D.Graphs)
    {β : ℝ} (hb : 0 < β)
    (hg : Tendsto (fun i => log (D.M G i) / D.T i) atTop (𝓝 β))

include hb hg

lemma rate_of_size : Rate atTop D.T (D.M G) β := by
  refine ⟨?_,hg⟩
  filter_upwards [hg.eventually (lt_mem_nhds hb)] with i hi
  have h : 0 ≤ D.M G i := Nat.cast_nonneg _
  refine lt_of_le_of_ne h ?_
  intro he
  simp [← he] at hi

include H

/-- Both limits apply to a single, arbitrarily varying graph sequence. -/
theorem large :
    ProbLimit atTop (fun i => (D.studies G i).P)
      (fun i x => (D.studies G i).maximum none x / D.T i) (highRoot β) ∧
    ProbLimit atTop (fun i => (D.studies G i).P)
      (fun i x => (D.studies G i).minimum none x / D.T i) (lowRoot β) :=
  (D.uniform H G).unmarked (D.rate_of_size G hb hg) hb

theorem at_zero (h : 1 ≤ β) :
    ProbLimit atTop (fun i => (D.studies G i).P)
      (fun i x => (D.studies G i).minimum none x / D.T i) 0 := by
  simpa only [low_zero h] using (D.large H G hb hg).2

theorem joint_limits (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun i => (D.studies G i).P.pr (fun x => ∀ c : Label,
      |(D.studies G i).maximum c x / (density c * D.T i) - highRoot (β/density c)| < ε ∧
      |(D.studies G i).minimum c x / (density c * D.T i) - lowRoot (β/density c)| < ε))
        atTop (𝓝 1) :=
  (D.uniform H G).simultaneous (D.rate_of_size G hb hg) hb ε he

theorem abundance (c : Label) {z : ℝ} {b : Bool} (hz : 0 < z) (hs : 0 < sign b * log z) :
    ProbLimit atTop (fun i => (D.studies G i).P)
      (fun i x => log (1 + (D.studies G i).hits c b (Tilt.large (density c * D.T i) b z) x)
        / D.T i) (max (β - density c * rate z) 0) :=
  (D.uniform H G).large_abundance (D.rate_of_size G hb hg) c hz hs

omit hb hg in
theorem intermediate (hm : Tendsto (D.M G) atTop atTop)
    (hl : Tendsto (fun i => log (D.M G i) / D.T i) atTop (𝓝 0)) (c : Label) (b : Bool) :
    ProbLimit atTop (fun i => (D.studies G i).P)
      (fun i x => ((D.studies G i).peak c b x - sign b * (density c * D.T i)) /
        √(2 * (density c * D.T i) * log (D.M G i))) 1 :=
  (D.uniform H G).intermediate hm hl c b

end ProductBr.Tower
