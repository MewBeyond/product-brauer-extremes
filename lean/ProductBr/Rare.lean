import ProductBr.Regime

noncomputable section
open Finset Filter Topology
namespace ProductBr

/-- Events with vanishing probabilities on changing finite spaces. -/
def Rare {α : Type} (l : Filter α) {Ω : α → Type} [∀ i, Fintype (Ω i)]
    (P : ∀ i, Law (Ω i)) (A : ∀ i, Ω i → Prop) : Prop :=
  Tendsto (fun i => (P i).pr (A i)) l (𝓝 0)

/-- Convergence in probability, with the strict tolerance in the good event. -/
def ProbLimit {α : Type} (l : Filter α) {Ω : α → Type} [∀ i, Fintype (Ω i)]
    (P : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Rare l P (fun i y => ε ≤ |f i y-x|)

variable {α : Type} {l : Filter α} {Ω : α → Type} [∀ i, Fintype (Ω i)]
  {P : ∀ i, Law (Ω i)} {A E : ∀ i, Ω i → Prop}

theorem rare_of_bound {u : α → ℝ} (h : Tendsto u l (𝓝 0))
    (he : ∀ᶠ i in l, (P i).pr (A i) ≤ u i) : Rare l P A :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun i => (P i).pr_nn _) he

theorem Rare.mono (h : Rare l P A) (he : ∀ᶠ i in l, ∀ y, E i y → A i y) : Rare l P E :=
  rare_of_bound h (he.mono fun i hi => (P i).pr_mono hi)

theorem Rare.or (h : Rare l P A) (he : Rare l P E) :
    Rare l P (fun i y => A i y ∨ E i y) := by
  unfold Rare at h he
  have h1 := h.add he
  rw [add_zero] at h1
  refine rare_of_bound h1 (.of_forall fun i => ?_)
  have h2 := (P i).mono (fun x => bit_or_le (A i x) (E i x))
  rwa [Law.add _ (fun x => bit (A i x)) (fun x => bit (E i x))] at h2

theorem finite_union {κ : Type} [Fintype κ] {D : κ → ∀ i, Ω i → Prop}
    (h : ∀ j, Rare l P (D j)) : Rare l P (fun i y => ∃ j, D j i y) := by
  unfold Rare at h
  have h1 := tendsto_finset_sum univ fun j _ => h j
  rw [sum_const_zero] at h1
  refine rare_of_bound h1 (.of_forall fun i => ?_)
  simpa only [mem_univ,true_and] using (P i).union univ (fun j => D j i)

theorem Rare.negate (h : Rare l P A) :
    Tendsto (fun i => (P i).pr (fun y => ¬A i y)) l (𝓝 1) := by
  unfold Rare at h
  simpa only [Law.pr_not,sub_zero] using h.const_sub 1

end ProductBr
