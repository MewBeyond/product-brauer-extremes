import ProductBr.UnionLoss

noncomputable section
open Finset
namespace ProductBr

variable {Ω Λ Γ : Type} [Fintype Ω] [Fintype Λ] [Fintype Γ]
  {P : Law Ω} {D : Law Λ} {G : Law Γ}

structure Joint (P : Law Ω) (D : Law Λ) where
  dist : Law (Ω × Λ)
  left (f : Ω → ℝ) : dist.E (fun z => f z.1) = P.E f
  right (f : Λ → ℝ) : dist.E (fun z => f z.2) = D.E f

namespace Joint

open scoped Classical

variable (J : Joint P D)

lemma left_pr (A : Ω → Prop) : J.dist.pr (fun z => A z.1) = P.pr A := J.left (fun x => bit (A x))

lemma right_pr (A : Λ → Prop) : J.dist.pr (fun z => A z.2) = D.pr A := J.right (fun x => bit (A x))

lemma map_left : J.dist.map Prod.fst = P :=
  Law.map_ext fun _ => (Law.map_E _ _ _).trans (J.left _)

lemma map_right : J.dist.map Prod.snd = D :=
  Law.map_ext fun _ => (Law.map_E _ _ _).trans (J.right _)

lemma rows (x : Ω) : ∑ y, J.dist.w (x,y) = P.w x := by
  rw [← P.pr_atom,← J.left_pr]
  rw [Law.pr,Law.E,Fintype.sum_prod_type,sum_comm]
  simp [bit]

lemma cols (y : Λ) : ∑ x, J.dist.w (x,y) = D.w y := by
  rw [← D.pr_atom,← J.right_pr]
  simp [Law.pr,Law.E,bit,Fintype.sum_prod_type]

def ofWeights (P : Law Ω) (D : Law Λ) (w : Ω → Λ → ℝ)
    (hn : ∀ x y, 0 ≤ w x y) (hr : ∀ x, ∑ y, w x y = P.w x)
    (hc : ∀ y, ∑ x, w x y = D.w y) : Joint P D where
  dist :=
    { w := fun z => w z.1 z.2
      nn := fun _ => hn _ _
      total := by simp only [Fintype.sum_prod_type,hr,P.total] }
  left f := by simp only [Law.E,Fintype.sum_prod_type,← sum_mul,hr]
  right f := by
    simp only [Law.E,Fintype.sum_prod_type]
    rw [sum_comm]; simp_rw [← sum_mul,hc]

def map {A B : Type} [Fintype A] [Fintype B] (f : Ω → A) (g : Λ → B) :
    Joint (P.map f) (D.map g) where
  dist := J.dist.map fun z => (f z.1,g z.2)
  left h := by rw [Law.map_E,Law.map_E]; exact J.left (fun x => h (f x))
  right h := by rw [Law.map_E,Law.map_E]; exact J.right (fun y => h (g y))

def image (P : Law Ω) (f : Ω → Λ) : Joint P (P.map f) where
  dist := P.map fun x => (x,f x)
  left _ := P.map_E _ _
  right _ := by rw [Law.map_E,Law.map_E]

def reverse : Joint D P where
  dist := J.dist.map Prod.swap
  left f := by rw [Law.map_E]; exact J.right f
  right f := by rw [Law.map_E]; exact J.left f

end Joint

end ProductBr
