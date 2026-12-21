import ProductBr.Maximal
import ProductBr.Glue

noncomputable section
open Finset
namespace ProductBr

open scoped Classical

variable {Ω Λ Γ : Type} [Fintype Ω] [Fintype Λ] [Fintype Γ]
  {P : Law Ω} {D : Law Λ} {G : Law Γ}

variable {κ : Type} {a b r s : ℝ} {f : Ω → κ → ℝ} {g : Λ → κ → ℝ} {h : Γ → κ → ℝ}

def close (a : ℝ) (x y : κ → ℝ) := ∀ i, |x i - y i| ≤ a

/-- A witness on the original sample spaces, before applying a threshold. -/
def Link (P : Law Ω) (D : Law Λ) (f : Ω → κ → ℝ) (g : Λ → κ → ℝ) (a r : ℝ) : Prop :=
  ∃ J : Joint P D, J.dist.pr (fun z => ¬ close a (f z.1) (g z.2)) ≤ r

namespace Link

theorem increase (H : Link P D f g a r) (ha : a ≤ b) (hr : r ≤ s) : Link P D f g b s := by
  obtain ⟨J,hJ⟩ := H
  exact ⟨J,(Law.pr_mono _ (fun _ hn hc => hn fun i => (hc i).trans ha)).trans (hJ.trans hr)⟩

theorem reverse (H : Link P D f g a r) : Link D P g f a r := by
  obtain ⟨J,hJ⟩ := H
  refine ⟨J.reverse,?_⟩
  rw [Joint.reverse,Law.map_pr]
  exact (J.dist.pr_mono (fun _ hn hc => hn fun i => by rw [abs_sub_comm]; exact hc i)).trans hJ

theorem chain (H : Link P D f g a r) (K : Link D G g h b s) :
    Link P G f h (a+b) (r+s) := by
  obtain ⟨J,hJ⟩ := H
  obtain ⟨M,hM⟩ := K
  exact ⟨J.paste M,(J.paste_error M (A:=fun x y => close a (f x) (g y))
    (B:=fun y z => close b (g y) (h z)) (H:=fun x z => close (a+b) (f x) (h z))
    (fun _ _ _ h1 h2 i =>
    (abs_sub_le _ _ _).trans (add_le_add (h1 i) (h2 i)))).trans (add_le_add hJ hM)⟩

theorem observe {y : Ω → Λ}
    (H : P.pr (fun x => ∃ i, a < |f x i - g (y x) i|) ≤ r) :
    Link P (P.map y) f g a r := by
  refine ⟨Joint.image _ _,?_⟩
  rw [Joint.image,Law.map_pr]
  simpa only [close,not_forall,not_le] using H

theorem match_law {Q : Law Ω} (H : Variation P Q r) (f : Ω → κ → ℝ) :
    Link P Q f f 0 r := by
  refine ⟨Joint.maximal P Q, (Law.pr_mono _ ?_).trans (Joint.from_variation P Q H)⟩
  rintro ⟨x,y⟩ hn he
  change x = y at he
  subst x
  exact hn fun i => by simp

theorem bound (H : Link P D f g a r) {A : Ω → Prop} {B : Λ → Prop}
    (ht : ∀ x y, close a (f x) (g y) → A x → B y) :
    P.pr A ≤ D.pr B + r := by
  obtain ⟨J,hJ⟩ := H
  rw [← J.left_pr,← J.right_pr]
  refine (J.dist.pr_mono (fun z hz =>
    or_iff_not_imp_left.mpr (fun hny hc => hny (ht _ _ hc hz)))).trans
    ((J.dist.union_two _ _).trans (add_le_add le_rfl hJ))

end Link

end ProductBr
