import ProductBr.CutGrid

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Extreme.Cut

variable {D : Finset Cut}

lemma covers (i : D) {t : Bool → ℝ → ℝ} {m x : ℝ}
    (h : (ray i).contains m t x) :
    ∃ j ∈ suffix i, (cell j).contains m t x := by
  classical
  let u := (suffix i).filter fun j => (ray j).contains m t x
  have hu : i ∈ u := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl,rfl,le_rfl⟩,h⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image u (fun j => j.val.z) ⟨i,hu⟩
  obtain ⟨hs,hx⟩ := mem_filter.mp hj
  obtain ⟨-,hk,hb,hz⟩ := mem_filter.mp hs
  refine ⟨j,hs,hx.1,?_⟩
  intro z he h1
  obtain ⟨k,hk',hb',hz',rfl⟩ := member (i:=j) he
  refine hz'.not_ge (hmax k (mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,hk.trans hk',hb.trans hb',hz.trans hz'.le⟩,?_⟩))
  rw [ray,Bin.ray_contains,← hb']
  exact h1

variable {α : Type} {l : Filter α} {M T : α → ℝ} {rho : ℝ}
  {t : α → Bool → ℝ → ℝ} {a : Bool → ℝ} (U : Calibration l M T rho t a)
include U

lemma includes {i j : D} (h : j ∈ suffix i) :
    ∀ᶠ r in l, ∀ m (x : Label → ℝ),
      (cell j).contains m (t r) (x j.val.kind) → (ray i).contains m (t r) (x i.val.kind) := by
  obtain ⟨-,hk,hb,hz⟩ := mem_filter.mp h
  filter_upwards [U.weak j.val.side hz] with r hr m x h1
  rw [ray,Bin.ray_contains,hk,hb]
  exact crosses_mono hr h1.1

open scoped Classical in
theorem partition (i : D) :
    ∀ᶠ r in l, ∀ m (x : Label → ℝ),
      (if (ray i).contains m (t r) (x i.val.kind) then 1 else 0 : ℕ) =
        ∑ j ∈ suffix i, if (cell j).contains m (t r) (x j.val.kind) then 1 else 0 := by
  have hm := eventually_all_finset (suffix i) |>.mpr (fun _ h => includes U h)
  have hd := eventually_all.mpr (fun j => eventually_all.mpr (U.disjoint (disjoint D) j))
  filter_upwards [hm,hd] with r hr he m x
  split_ifs with h
  · obtain ⟨j,hj,ha⟩ := covers i h
    have hk := (mem_filter.mp hj).2.1
    rw [sum_eq_single_of_mem j hj]
    · rw [← hk,if_pos ha]
    intro k h1 h2
    rw [if_neg]
    intro hx
    have hy := (mem_filter.mp h1).2.1
    rw [← hy] at hx
    exact h2 (he k j _ _ (hy.symm.trans hk) hx ha)
  symm
  exact sum_eq_zero fun j hj => if_neg (h ∘ hr j hj m x)

end ProductBr.Extreme.Cut
