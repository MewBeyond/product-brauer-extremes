import ProductBr.Regime

noncomputable section
open Finset
namespace ProductBr.Law

variable {V : Type} [Fintype V] [DecidableEq V] {X Y : V → Type}
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  (P : ∀ v, Law (X v)) (Q : ∀ v, Law (Y v))
  (g : Finset V → (∀ v, X v) → (∀ v, Y v) → ℝ)

def averaged (s : Finset V) := (family P).E fun x => (family Q).E fun y => g s x y

lemma replace_one {s : Finset V} {v : V} {B : ℝ}
    (h : ∀ x y, |(P v).E (fun a => g s (Function.update x v a) y) -
      (Q v).E (fun b => g (insert v s) x (Function.update y v b))| ≤ B) :
    |averaged P Q g s - averaged P Q g (insert v s)| ≤ B := by
  unfold averaged
  rw [refresh P v]
  apply Law.abs_diff
  intro x
  rw [swap (P v),refresh Q v (fun y => g (insert v s) x y)]
  exact Law.abs_diff _ (h x)

theorem replace_all {B : ℝ}
    (h : ∀ s v, v ∉ s → ∀ x y, |(P v).E (fun a => g s (Function.update x v a) y) -
      (Q v).E (fun b => g (insert v s) x (Function.update y v b))| ≤ B) (s : Finset V) :
    |averaged P Q g ∅ - averaged P Q g s| ≤ s.card * B := by
  induction s using Finset.induction with
  | empty => simp
  | @insert v s hv ih =>
    refine (abs_sub_le _ (averaged P Q g s) _).trans ?_
    rw [card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ih (replace_one P Q g (h s v hv))

theorem transpose {J : Type} [Fintype J] [DecidableEq J] {A : V → J → Type}
    [∀ v i, Fintype (A v i)] (D : ∀ v i, Law (A v i))
    (f : (∀ i v, A v i) → ℝ) :
    ((family fun v => family (D v)).E fun y => f (fun i v => y v i)) =
      (family fun i => family (fun v => D v i)).E f := by
  let e : (∀ v i, A v i) ≃ (∀ i v, A v i) :=
    ⟨fun y i v => y v i,fun y v i => y i v,fun _ => rfl,fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ fun y => ?_
  simp only [family,e,Equiv.coe_fn_mk,prod_comm (s:=univ (α:=V)) (t:=univ (α:=J))]

end ProductBr.Law
