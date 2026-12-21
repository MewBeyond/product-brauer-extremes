import ProductBr.Product

noncomputable section
open Finset
namespace ProductBr.Law

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω Λ : ι → Type}
  [∀ i, Fintype (Ω i)] [∀ i, Fintype (Λ i)] (D : ∀ i, Law (Ω i))

theorem push (f : ∀ i, Ω i → Λ i) :
    (family D).map (fun x i => f i (x i)) = family (fun i => (D i).map (f i)) := by
  apply Law.ext; intro y
  change (family D).pr (fun x => (fun i => f i (x i)) = y) =
    ∏ i, (D i).pr (fun z => f i z = y i)
  rw [← family_pr D (fun i z => f i z = y i)]
  exact Law.pr_cong _ (fun x => funext_iff)

theorem push_eval (f : ∀ i, Ω i → Λ i) (g : (∀ i, Λ i) → ℝ) :
    (family (fun i => (D i).map (f i))).E g =
      (family D).E fun x => g (fun i => f i (x i)) := by rw [← push D f,map_E]

theorem push_pr (f : ∀ i, Ω i → Λ i) (g : (∀ i, Λ i) → Prop) :
    (family (fun i => (D i).map (f i))).pr g =
      (family D).pr fun x => g (fun i => f i (x i)) := by rw [← push D f,map_pr]

end ProductBr.Law
