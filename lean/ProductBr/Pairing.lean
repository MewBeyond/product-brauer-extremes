import ProductBr.Condition

noncomputable section
open Finset
namespace ProductBr

/-- The listed orientation is used only for evaluating two-place functions. -/
structure Pairing (V E : Type) where
  l : E → V
  r : E → V
  ne : ∀ e, l e ≠ r e
  simple : ∀ e f, (l e = l f ∨ l e = r f) → (r e = l f ∨ r e = r f) → e = f

namespace Pairing

variable {V E : Type} [DecidableEq V] (G : Pairing V E)

def ends (e : E) : Finset V := {G.l e,G.r e}

@[simp] lemma mem (v : V) (e : E) : v ∈ G.ends e ↔ v = G.l e ∨ v = G.r e := by
  simp [ends]

@[simp] lemma size (e : E) : (G.ends e).card = 2 := by simp [ends,G.ne]

lemma ext_edge {e f : E} (h : G.ends e ⊆ G.ends f) : e = f :=
  G.simple e f ((G.mem _ _).mp (h (by simp))) ((G.mem _ _).mp (h (by simp)))

lemma wing {e f : E} (h : e ≠ f) : ∃ v ∈ G.ends e, v ∉ G.ends f := by
  by_contra! hc
  exact h (G.ext_edge fun _ hv => hc _ hv)

lemma distinct_leaves {v : V} {e f : E} (he : v ∈ G.ends e)
    (hf : v ∈ G.ends f) (hne : e ≠ f) :
    Disjoint ((G.ends e).erase v) ((G.ends f).erase v) := by
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨han,hav⟩ := mem_erase.mp ha
  have hsub : ({a,v} : Finset V) ⊆ G.ends e := by simp [insert_subset_iff,hav,he]
  have heq := eq_of_subset_of_card_le hsub (by simp [han])
  apply hne
  exact G.ext_edge (by rw [← heq]; simp [insert_subset_iff,(mem_erase.mp hb).2,hf])

lemma leaves_read {v : V} {e : E} {Ω : V → Type} {a : (∀ i, Ω i) → ℝ}
    (ha : Reads (G.ends e) a) (z : Ω v) :
    Reads ((G.ends e).erase v) (fun x => a (Function.update x v z)) := by
  intro x y h
  refine ha _ _ fun i hi => ?_
  by_cases he : i = v
  · subst i; simp
  simp [he,h i (mem_erase.mpr ⟨he,hi⟩)]

variable [Fintype E]

def star (v : V) : Finset E := univ.filter (fun e => v ∈ G.ends e)
def near (e : E) : Finset E := univ.filter (fun f => ¬ Disjoint (G.ends e) (G.ends f))

@[simp] lemma at_star (e : E) (v : V) : e ∈ G.star v ↔ v ∈ G.ends e :=
  mem_filter.trans (and_iff_right (mem_univ _))

@[simp] lemma at_near (f e : E) :
    f ∈ G.near e ↔ ¬ Disjoint (G.ends e) (G.ends f) :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma neighbors [DecidableEq E] (e : E) :
    G.near e = G.star (G.l e) ∪ G.star (G.r e) := by
  ext f
  simp only [at_near,mem_union,at_star]
  rw [ends,disjoint_insert_left,disjoint_singleton_left]
  tauto

lemma degree [DecidableEq E] {Δ : ℝ} (hd : ∀ v, ((G.star v).card : ℝ) ≤ Δ) (e : E) :
    ((G.near e).card : ℝ) ≤ 2*Δ := by
  rw [G.neighbors,two_mul]
  exact (Nat.cast_le.mpr (card_union_le _ _)).trans (by rw [Nat.cast_add]; exact add_le_add (hd _) (hd _))

end Pairing

end ProductBr
