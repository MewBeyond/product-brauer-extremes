import ProductBr.SingleType

noncomputable section
open Filter
namespace ProductBr

/-- A fixed list, a tower of finite fields, and the classical data in
those fields. There is no graph in these inputs. -/
structure Tower where
  base : Family
  extension : ∀ i, base.Extension i
  data : ∀ i, Family.Arithmetic (extension i)

namespace Tower

variable (D : Tower)

def Geometry : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, (D.data i).Equidistributed C

abbrev Graphs := ℕ → Family.Layout D.base

def studies (G : D.Graphs) (i : ℕ) := (D.data i).run (G i)

theorem uniform (h : D.Geometry) (G : D.Graphs) : Regime atTop (D.studies G) := by
  obtain ⟨C,hc,he⟩ := h
  exact from_one D.base.grow hc (he.mono fun i hi => (D.data i).transfer hi (G i))

end Tower

/-- Subsequences of levels and graph shapes may be chosen together.
No arithmetic estimate depends on that choice. -/
theorem Tower.along (D : Tower) (h : D.Geometry) {α : Type} {l : Filter α}
    {n : α → ℕ} (hn : Tendsto n l atTop) (G : α → Family.Layout D.base) :
    Regime l (fun i => (D.data (n i)).run (G i)) := by
  obtain ⟨C,hc,he⟩ := h
  exact from_one (D.base.grow.comp hn) hc ((hn.eventually he).mono fun i hi =>
    (D.data (n i)).transfer hi (G i))

end ProductBr
