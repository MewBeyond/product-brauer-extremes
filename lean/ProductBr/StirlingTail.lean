import ProductBr.Stirling

noncomputable section
open Real Filter Topology
namespace ProductBr.Normal

def envelope (p : ℝ) := sSup {e | ∃ n : ℕ, p ≤ n ∧ |drift n| = e}

lemma enveloped {p : ℝ} {n : ℕ} (h : p ≤ n) : |drift n| ≤ envelope p := by
  refine le_csSup (drift_zero.abs.bddAbove_range.mono ?_) ?_
  · rintro e ⟨k,_,rfl⟩
    exact ⟨k,rfl⟩
  exact ⟨n,h,rfl⟩

lemma envelope_nn (p : ℝ) : 0 ≤ envelope p := by
  apply Real.sSup_nonneg
  rintro e ⟨n,_,rfl⟩
  exact abs_nonneg _

theorem envelope_small : Tendsto envelope atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall (fun p => ha.trans_le (envelope_nn _)),?_⟩
  intro ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((tendsto_order.mp drift_zero.abs).2 (ε/2)
    (by simpa using half_pos hε))
  filter_upwards [eventually_ge_atTop (k:ℝ)] with p hp
  refine lt_of_le_of_lt (b:=ε/2) ?_ (by linarith)
  apply Real.sSup_le _ (by positivity)
  rintro _ ⟨n,hn,rfl⟩
  exact (hk _ (by exact_mod_cast hp.trans hn)).le

def slack (p : ℝ) := 100/p + envelope p

theorem slack_small : Tendsto slack atTop (𝓝 0) := by
  simpa only [slack,id_eq,zero_add] using
    ((tendsto_const_nhds (x:=(100:ℝ))).div_atTop tendsto_id).add envelope_small

end ProductBr.Normal
