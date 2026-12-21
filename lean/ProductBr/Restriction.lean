import ProductBr.Coordinates

noncomputable section
open Finset
namespace ProductBr.Law

variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
  [∀ i, Fintype (β i)] (D : ∀ i, Law (β i)) (s : Finset ι)

def restrict (x : ∀ i, β i) : ∀ i : s, β i := fun i => x i

theorem law_restrict :
    (family D).map (restrict (β:=β) s) = family (fun i : s => D i) := by
  classical
  apply map_ext
  intro f
  refine sum_congr rfl fun x _ => congrArg (· * f x) ?_
  rw [← pr_atom,map_pr]
  let g := fun i (y : β i) => if hi : i ∈ s then bit (y = x ⟨i,hi⟩) else 1
  have hc (y : ∀ i, β i) : bit (restrict s y = x) = ∏ i ∈ s, g i (y i) := by
    rw [← prod_attach, show s.attach = univ from rfl]
    simp only [g,dif_pos (Subtype.property _)]
    rw [← bit_prod univ (fun i : s => y i = x i)]
    simp [restrict,funext_iff]
  rw [pr]
  simp_rw [hc]
  rw [family_sub D s g,← prod_attach]
  refine prod_congr rfl ?_
  intro i _
  simp only [g,dif_pos i.property]
  exact pr_atom _ _

theorem on_subset (f : (∀ i : s, β i) → ℝ) :
    (family (fun i : s => D i)).E f = (family D).E (fun x => f (restrict s x)) := by
  rw [← law_restrict,map_E]

end ProductBr.Law
