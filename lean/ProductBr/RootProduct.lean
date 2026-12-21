import ProductBr.Peel
import ProductBr.Weil

noncomputable section
open Finset Polynomial
namespace ProductBr.Sylvester

variable {R : Type} [CommRing R] [Nontrivial R] {m : ℕ} {I H : Type}

omit [Nontrivial R] in
lemma base (f : R[X]) (m : ℕ) : table f 1 0 m = 1 := by
  ext i j
  simp [table,col,coeff_X_pow,Matrix.one_apply,Fin.ext_iff]

lemma degree (a : I → R) (s : Finset I) :
    (∏ i ∈ s, (X-C (a i))).natDegree = s.card := by
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

lemma evaluate (f : R[X]) (hf : f.natDegree ≤ m) (a : I → R) (s : Finset I) :
    (table f (∏ i ∈ s, (X-C (a i))) s.card (s.card + m)).det =
      ∏ i ∈ s, f.eval (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [base]
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,step f _ hf (degree a s).le (a i),
      prod_insert hi,ih]

/-- In this coefficient order, the roots come from the second input. -/
theorem product (f : R[X]) (a : I → R) (s : Finset I) :
    resultant f (∏ i ∈ s, (X-C (a i))) = ∏ i ∈ s, f.eval (a i) := by
  rw [resultant,sylvester_table _ _ le_rfl le_rfl,degree,evaluate f le_rfl]

variable [Fintype I] [Fintype H]

def poly (a : I → R) := ∏ i, (X - C (a i))

theorem root_product (a : I → R) (b : H → R) :
    resultant (poly b) (poly a) = Surface.cross a b := by
  simp only [poly,product,eval_prod,eval_sub,eval_X,eval_C,Surface.cross]

end ProductBr.Sylvester
