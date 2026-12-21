import ProductBr.Columns

noncomputable section
open Finset
namespace ProductBr.Columns

variable {κ E : Type} (e : κ ↪ E)

/-- One total coordinate for each selected edge. -/
def totals : Columns κ E 1 where
  edge := e
  kind := fun _ => none
  density_eq _ := rfl
  unique _ _ h _ := e.injective h

/-- Every selected edge contributes both signs of the discriminant.
The labels are independent of the directions of the deviations. -/
def colored : Columns (κ × Bool) E (1/2) where
  edge := fun i => e i.1
  kind := fun i => some i.2
  density_eq _ := rfl
  unique _ _ h k := Prod.ext (e.injective h) (Option.some.inj k)

end ProductBr.Columns
