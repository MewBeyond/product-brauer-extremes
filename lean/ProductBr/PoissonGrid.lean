import ProductBr.Convolution

noncomputable section
open Finset Real
namespace ProductBr.Poi

open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma transpose {A : Type} [Fintype A] (D : ι → κ → Law A) :
    (Law.family (fun i => Law.family (D i))).map (fun x j i => x i j) =
      Law.family (fun j => Law.family (fun i => D i j)) := by
  apply Law.ext
  intro y
  have he : ∀ x : ι → κ → A, (fun j i => x i j) = y ↔ x = fun i j => y j i := by
    intro x
    constructor
    · intro h; rw [← h]
    intro h; rw [h]
  change (Law.family (fun i => Law.family (D i))).pr (fun x => (fun j i => x i j) = y) = _
  simp_rw [he]
  rw [Law.pr_atom]
  exact prod_comm

variable {r : ι → ℝ} (N : ℕ) (hr : ∀ i, 0 ≤ r i)

def vector (κ : Type) [Fintype κ] [DecidableEq κ] {p : ℝ} (hp : 0 ≤ p) :=
  Law.family fun _j : κ => censored N hp

def grid (κ : Type) [Fintype κ] [DecidableEq κ] :=
  Law.family fun i => vector N κ (hr i)

theorem grid_event (A : κ → ℕ → Prop)
    (hc : ∀ j n, N+2 ≤ n → (A j n ↔ A j (N+2))) :
    (grid N hr κ).pr (fun x => ∀ j, A j (∑ i, (x i j).val)) =
      ∏ j, pr (∑ i, r i) (A j) := by
  let B := fun (y : κ → ι → Cap N) => ∀ j, A j (∑ i, (y j i).val)
  have he : (grid N hr κ).map (fun x j i => x i j) =
      Law.family (fun _j : κ => row N hr) :=
    transpose fun i _ => censored N (hr i)
  rw [← show ((grid N hr κ).map (fun x j i => x i j)).pr B =
      (grid N hr κ).pr (fun x => ∀ j, A j (∑ i, (x i j).val)) from Law.map_pr _ _ B,he]
  unfold B
  rw [Law.family_pr (fun _j : κ => row N hr) (fun j y => A j (∑ i, (y i).val))]
  exact prod_congr rfl fun j _ => row_event N hr (A j) (hc j)

end ProductBr.Poi
