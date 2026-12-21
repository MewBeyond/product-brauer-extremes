import ProductBr.UnionLoss

noncomputable section
open Finset
namespace ProductBr

open scoped Classical

variable {κ : Type} [Fintype κ]
  {P : Law (Finset κ)} {q r C : ℝ}

/-- Bounds for one letter. Events indexed by the same prime are allowed
to have arbitrary higher-order dependence. -/
structure Pattern (P : Law (Finset κ)) (q r C : ℝ) : Prop where
  size : 1 ≤ q
  main : 0 ≤ r
  freq : r ≤ 1/q
  err : 0 ≤ C
  single (i : κ) : |P.pr (fun a => i ∈ a) - r| ≤ C/q^2
  pair (i j : κ) : i ≠ j → P.pr (fun a => i ∈ a ∧ j ∈ a) ≤ C/q^2

lemma active_bound (P : Law (Finset κ)) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ i, P.pr (fun b => i ∈ b) ≤ a) :
    P.pr (· ≠ ∅) ≤ (Fintype.card κ:ℝ)*a := by
  refine (P.pr_mono (B:=fun b => ∃ i ∈ (univ:Finset κ), i ∈ b) ?_).trans
    (P.union_bound (A:=fun i b => i ∈ b) (by simp) ha (fun i _ => h i))
  intro b hb
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hb
  exact ⟨i,mem_univ _,hi⟩

namespace Pattern

theorem empty (h : Pattern P q r C) :
    1 - Fintype.card κ * (r + C/q^2) ≤ P.w ∅ := by
  have ha : 0 ≤ r + C/q^2 := add_nonneg h.main (div_nonneg h.err (sq_nonneg _))
  have hb := active_bound P ha (fun i => by linarith [(abs_le.mp (h.single i)).2])
  change P.pr (fun b => ¬ b = ∅) ≤ _ at hb
  rw [P.pr_not,P.pr_atom] at hb
  linarith

theorem atom (h : Pattern P q r C) (i : κ) :
    r - (Fintype.card κ + 1)*C/q^2 ≤ P.w {i} := by
  let A := fun j (b : Finset κ) => i ≠ j ∧ i ∈ b ∧ j ∈ b
  have hb : P.pr (fun b => ∃ j ∈ univ, A j b) ≤ (Fintype.card κ:ℝ)*(C/q^2) := by
    refine P.union_bound (A:=A) (by simp) (div_nonneg h.err (sq_nonneg _)) ?_
    intro j _
    by_cases e : i = j
    · simpa [A,e,Law.pr] using div_nonneg h.err (sq_nonneg q)
    exact (P.pr_mono (fun _ hx => hx.2)).trans (h.pair i j e)
  have he : P.pr (fun b => i ∈ b) ≤ P.pr (· = {i}) +
      P.pr (fun b => ∃ j ∈ univ, A j b) := by
    refine (P.pr_mono ?_).trans (P.union_two _ _)
    intro b hi
    by_cases hs : b = {i}
    · exact Or.inl hs
    right
    by_contra! hc
    apply hs
    ext j
    rw [mem_singleton]
    exact ⟨fun hj => by_contra fun hne => hc j (mem_univ _) ⟨Ne.symm hne,hi,hj⟩,
      fun hji => hji.symm ▸ hi⟩
  rw [P.pr_atom] at he
  rw [show (Fintype.card κ + 1)*C/q^2 = (Fintype.card κ:ℝ)*(C/q^2)+C/q^2 by ring]
  linarith [(abs_le.mp (h.single i)).1]

end Pattern

end ProductBr
