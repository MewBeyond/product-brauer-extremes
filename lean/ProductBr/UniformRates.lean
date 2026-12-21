import ProductBr.Observation

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr

lemma Rate.bracket {α : Type} {l : Filter α} {B f : α → ℝ} {w δ : ℝ}
    (h : Rate l B f w) (hs : Tendsto B l atTop) (hδ : 0 < δ) :
    ∀ᶠ i in l, exp ((w-δ)*B i) ≤ f i ∧ f i ≤ exp ((w+δ)*B i) := by
  have h1 := (Rate.lin_exp hs (w-δ)).less h hs (by linarith)
  have h2 := h.less (Rate.lin_exp hs (w+δ)) hs (by linarith)
  exact (negligible h.pos h1).and (negligible (.of_forall fun _ => exp_pos _) h2)

namespace Run

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F}
  {B z : α → ℝ} {c : Label} {b : Bool} {w : ℝ} (H : Run l S B c b z w)
include H
variable {δ : ℝ} (hδ : 0 < δ)
include hδ

lemma margins :
    ∀ᶠ i in l, ∀ e, exp ((-w-δ)*B i) ≤ (S i).P.pr ((S i).event c b (z i) e) ∧
      (S i).P.pr ((S i).event c b (z i) e) ≤ exp ((-w+δ)*B i) := by
  have he := H.pull (fiber_proj l (fun i => (S i).E))
  apply fiber_all.mp
  exact (he.single (fun p => p.2)).bracket he.speed hδ

abbrev DistinctPair {d F : ℕ} (S : Study d F) := {a : S.E × S.E // a.1 ≠ a.2}

lemma pairs :
    ∀ᶠ i in l, ∀ e f, e ≠ f → (S i).P.pr (fun x => (S i).event c b (z i) e x ∧
      (S i).event c b (z i) f x) ≤ exp ((-2*w+δ)*B i) := by
  have he := H.pull (fiber_proj l (fun i => DistinctPair (S i)))
  have h1 := he.double (fun p => p.2.val.1) (fun p => p.2.val.2) (fun p => p.2.property)
  have h2 : ∀ᶠ i in l, ∀ j : DistinctPair (S i),
      (S i).P.pr (fun x => (S i).event c b (z i) j.val.1 x ∧ (S i).event c b (z i) j.val.2 x)
        ≤ exp ((-2*w+δ)*B i) :=
    fiber_all.mp ((h1.bracket he.speed hδ).mono fun _ h => h.2)
  exact h2.mono fun _ hi e f h => hi ⟨(e,f),h⟩

end Run

end ProductBr
