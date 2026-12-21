import ProductBr.Coordinates

noncomputable section
open Finset
namespace ProductBr.Law

variable {V : Type} [Fintype V] [DecidableEq V] {Ω : V → Type} [∀ i, Fintype (Ω i)]
  (D : ∀ i, Law (Ω i))

theorem refresh (v : V) (f : (∀ i, Ω i) → ℝ) :
    (family D).E f =
      (family D).E fun x => (D v).E fun z => f (Function.update x v z) := by
  have h := family_swap D {v} (fun x _ => f x)
  simp only [Law.const] at h
  rw [h]
  apply Law.cong
  intro x
  rw [← family_eval D v (fun z => f (Function.update x v z))]
  apply Law.cong
  intro y
  refine congrArg f (funext fun i => ?_)
  by_cases hi : i = v
  · subst i; simp
  simp [hi]

theorem condition (v : V) (f : (∀ i, Ω i) → ℝ) :
    (family D).E f =
      (D v).E fun z => (family D).E fun x => f (Function.update x v z) := by
  rw [refresh D v f,Law.swap]

lemma vertices {v w : V} (hne : v ≠ w) (f : Ω v → Ω w → ℝ) :
    (family D).E (fun x => f (x v) (x w)) = ((D v).pair (D w)).E (fun z => f z.1 z.2) := by
  rw [condition D v,Law.pair_E]
  simp only [Function.update_self,Function.update_of_ne hne.symm]
  exact Law.cong _ fun z => family_eval D w (f z)

lemma pair_test {v w : V} (hne : v ≠ w) (f : Ω v → Ω w → Prop) :
    (family D).pr (fun x => f (x v) (x w)) = ((D v).pair (D w)).pr (fun z => f z.1 z.2) :=
  vertices D hne (fun x y => bit (f x y))

lemma pr_condition (v : V) (A : (∀ i, Ω i) → Prop) :
    (family D).pr A =
      (D v).E fun z => (family D).pr fun x => A (Function.update x v z) :=
  condition D v _

lemma wing_bound (v : V) (A B : (∀ i, Ω i) → Prop) {b : ℝ}
    (hA : ∀ x, (D v).pr (fun z => A (Function.update x v z)) ≤ b)
    (hB : ∀ x z, B (Function.update x v z) ↔ B x) :
    (family D).pr (fun x => A x ∧ B x) ≤ b * (family D).pr B := by
  unfold pr
  rw [refresh D v, ← Law.mul]
  refine Law.mono _ fun x => ?_
  simp_rw [hB,bit_and]
  rw [Law.mulR]
  exact mul_le_mul_of_nonneg_right (hA _) (bit_nn _)

end ProductBr.Law
