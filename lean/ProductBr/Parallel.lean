import ProductBr.Joint
import ProductBr.LawMap

noncomputable section
open Finset
namespace ProductBr.Joint

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω Λ : ι → Type}
  [∀ i,Fintype (Ω i)] [∀ i,Fintype (Λ i)] {P : ∀ i, Law (Ω i)} {D : ∀ i, Law (Λ i)}

def parallel (J : ∀ i, Joint (P i) (D i)) : Joint (Law.family P) (Law.family D) where
  dist := (Law.family fun i => (J i).dist).map
    (fun z => ((fun i => (z i).1),(fun i => (z i).2)))
  left f := by
    have he : (fun i => (J i).dist.map Prod.fst) = P := funext fun i => (J i).map_left
    rw [Law.map_E,← Law.push_eval (fun i => (J i).dist) (fun _ => Prod.fst) f,he]
  right f := by
    have he : (fun i => (J i).dist.map Prod.snd) = D := funext fun i => (J i).map_right
    rw [Law.map_E,← Law.push_eval (fun i => (J i).dist) (fun _ => Prod.snd) f,he]

theorem parallel_E (J : ∀ i, Joint (P i) (D i)) (f : ∀ i, Ω i × Λ i → ℝ) :
    (parallel J).dist.E (fun z => ∏ i, f i (z.1 i,z.2 i)) =
      ∏ i, (J i).dist.E (f i) := by
  rw [parallel,Law.map_E]
  exact Law.family_E _ f

end ProductBr.Joint
