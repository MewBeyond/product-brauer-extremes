import ProductBr.Orthants

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {rho : ℝ} (B : ∀ i, Columns κ (S i).E rho)
variable (hr : 1/2 ≤ rho ∧ rho ≤ 1)
include H hr

lemma signed_box (x : κ → ℝ) :
    Tendsto (fun i => (S i).P.pr (fun y => ∀ j,
      Normal.half (x j) ((S i).standard (B i) y j))) l (𝓝 (∏ j, Normal.cdf (x j))) := by
  have h := Extreme.differences (fun i => (S i).P) (fun _ => 1)
    (fun j => Normal.coef (x j)) (fun j => Normal.endpoint (x j))
    (fun i y j b => b = true → |x j| < sign (Normal.side (x j)) * (S i).standard (B i) y j)
    (fun i y j => Normal.half (x j) ((S i).standard (B i) y j))
    (.of_forall fun _ _ _ => Normal.interval_bit _ _)
    (fun f => by simpa only [one_mul] using H.select_orthant B hr x f)
  simpa only [one_mul,Normal.project] using h

/-- Convergence of the closed joint distribution functions, including
negative thresholds and thresholds equal to zero. -/
theorem joint_gaussian (x : κ → ℝ) :
    Tendsto (fun i => (S i).P.pr (fun y => ∀ j, (S i).standard (B i) y j ≤ x j))
      l (𝓝 (∏ j, Normal.cdf (x j))) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    refine ((H.signed_box B hr x).eventually (lt_mem_nhds hy)).mono fun i hi =>
      hi.trans_le ((S i).P.pr_mono ?_)
    intro z hz j
    have he := hz j
    unfold Normal.half at he
    split at he
    · exact he
    exact he.le
  intro y hy
  have ht : Tendsto (fun t => ∏ j, Normal.cdf (x j+t)) (𝓝[>] (0:ℝ))
      (𝓝 (∏ j, Normal.cdf (x j))) := by
    refine tendsto_finset_prod univ fun j _ => ?_
    have h := (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_add (x j)
    rw [add_zero] at h
    exact Normal.continuous_cdf.continuousAt.tendsto.comp h
  obtain ⟨t,h1,h2⟩ := ((ht.eventually_lt_const hy).and self_mem_nhdsWithin).exists
  change 0 < t at h2
  refine ((H.signed_box B hr (fun j => x j+t)).eventually_lt_const h1).mono fun i hi =>
    lt_of_le_of_lt ((S i).P.pr_mono ?_) hi
  intro z hz j
  have h3 := lt_add_of_le_of_pos (hz j) h2
  simp only [Normal.half]
  split
  · exact h3.le
  exact h3

end ProductBr.Regime
