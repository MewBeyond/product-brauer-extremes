import ProductBr.VectorBounds

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Falling

variable {α : Type} {l : Filter α} {Ω : α → Type} [∀ i, Fintype (Ω i)]
  {κ : Type} [Fintype κ] [DecidableEq κ]
  {P : ∀ i, Law (Ω i)} {D : ∀ i, Ω i → κ → ℕ} {v : κ → ℝ}

omit [DecidableEq κ] in
lemma outer_limit (d : κ → ℕ) (v : κ → ℝ) (h : ℕ → κ → ℕ)
    (hs : ∀ k j, k ≤ h k j) :
    Tendsto (fun k => ∏ j, approxMass (h k j) (d j) (v j)) atTop
      (𝓝 (∏ j, Poi.mass (v j) (d j))) :=
  tendsto_finset_prod univ fun j _ =>
    (approx_limit (d j) (v j)).comp (tendsto_atTop_mono (fun k => hs k j) tendsto_id)

/-- Exact joint masses, obtained by finite Bonferroni bounds before taking
the outer limit. No independence of the original counts is required. -/
theorem Mixed.inversion (H : Mixed l P D v) (d : κ → ℕ) :
    Tendsto (fun i => (P i).pr (fun x => D i x = d)) l
      (𝓝 (∏ j, Poi.mass (v j) (d j))) := by
  have he := outer_limit d v (fun h _ => 2*h) (by intros; dsimp only; omega)
  have ho := fun j => outer_limit d v (fun h => orders h j) (by
    intro k i; simp only [orders]; split <;> omega)
  have hl := he.sub (tendsto_finset_sum univ fun j _ => he.sub (ho j))
  simp only [sub_self,sum_const_zero,sub_zero] at hl
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨k,hk⟩ := (hl.eventually (lt_mem_nhds hx)).exists
    have h := H.test (fun _ => 2*k) d
    have h1 := h.sub (tendsto_finset_sum univ fun j _ => h.sub (H.test (orders k j) d))
    exact (h1.eventually (lt_mem_nhds hk)).mono fun i hi =>
      hi.trans_le (integrated (P i) (D i) k d).1
  intro x hx
  obtain ⟨k,hk⟩ := (he.eventually_lt_const hx).exists
  exact ((H.test (fun _ => 2*k) d).eventually_lt_const hk).mono fun i hi =>
    (integrated (P i) (D i) k d).2.trans_lt hi

end ProductBr.Falling
