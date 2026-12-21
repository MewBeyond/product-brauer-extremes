import ProductBr.Inversion

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Falling

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def joint (v : κ → ℝ) (d : κ → ℕ) := ∏ j, Poi.mass (v j) (d j)

omit [DecidableEq κ] in
lemma joint_nn {v : κ → ℝ} (hv : ∀ j, 0 ≤ v j) (d : κ → ℕ) : 0 ≤ joint v d :=
  prod_nonneg fun j _ => Poi.nn (hv j) _

lemma cube_covers (s : Finset (κ → ℕ)) :
    ∀ᶠ n : ℕ in atTop, s ⊆ Fintype.piFinset (fun _ => range n) := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ d ∈ s, ∀ j, d j < n :=
    (eventually_all_finset _).mpr fun d _ => eventually_all.mpr fun _ => eventually_gt_atTop _
  exact h.mono fun _ hn d hd => Fintype.mem_piFinset.mpr fun j => mem_range.mpr (hn d hd j)

theorem normalized {v : κ → ℝ} (hv : ∀ j, 0 ≤ v j) : HasSum (joint v) 1 := by
  have h := tendsto_finset_prod univ fun j _ => (Poi.total (v j)).tendsto_sum_nat
  simp only [prod_const_one,prod_univ_sum] at h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := (h.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (Fintype.piFinset (fun _ : κ => range n))] with s hs
    exact lt_of_lt_of_le hn (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => joint_nn hv d))
  intro a ha
  filter_upwards with s
  obtain ⟨n,hn,he⟩ := ((cube_covers s).and (h.eventually_lt_const ha)).exists
  exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hn (fun d _ _ => joint_nn hv d)) he

end ProductBr.Falling
