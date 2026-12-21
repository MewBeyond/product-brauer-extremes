import ProductBr.Product

noncomputable section
open Finset
namespace ProductBr

/-- The test reads only the indicated positions of a word. -/
def Reads {ι : Type} {β : ι → Type} (s : Finset ι) (f : (∀ i, β i) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

namespace Law
variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]
  (D : ∀ i, Law (β i))

lemma family_sub (s : Finset ι) (f : ∀ i, β i → ℝ) :
    (family D).E (fun x => ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, (D i).E (f i) := by
  have h := family_E D (fun i x => if i ∈ s then f i x else 1)
  have e : ∀ i, (D i).E (fun x => if i ∈ s then f i x else 1) =
      if i ∈ s then (D i).E (f i) else 1 := by
    intro i; by_cases hi : i ∈ s <;> simp [hi]
  simpa only [e,prod_ite_mem,univ_inter] using h

lemma family_eval (i : ι) (f : β i → ℝ) :
    (family D).E (fun x => f (x i)) = (D i).E f := by
  have h := family_sub D {i} (fun j x => if h : j = i then f (h ▸ x) else 1)
  simpa using h

lemma family_swap (s : Finset ι) (f : (∀ i, β i) → (∀ i, β i) → ℝ) :
    (family D).E (fun x => (family D).E (fun y => f x y)) =
    (family D).E (fun x => (family D).E (fun y =>
      f (fun i => if i ∈ s then y i else x i) (fun i => if i ∈ s then x i else y i))) := by
  let W := (∀ i, β i)
  let a : W × W → W × W := fun z =>
    ((fun i => if i ∈ s then z.2 i else z.1 i), (fun i => if i ∈ s then z.1 i else z.2 i))
  have hi : Function.Involutive a := by
    intro z; apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [a,h]
  let P := family D
  let e : W × W ≃ W × W := ⟨a,a,hi,hi⟩
  have he : ∀ z, (P.pair P).w z = (P.pair P).w (e z) := by
    intro z
    simp only [P,pair,family,e,a,Equiv.coe_fn_mk,← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro i _
    by_cases h : i ∈ s <;> simp [h,mul_comm]
  have h : (P.pair P).E (fun z => f z.1 z.2) =
      (P.pair P).E (fun z => f (e z).1 (e z).2) := by
    exact (Fintype.sum_equiv e _ (fun z => (P.pair P).w z * f z.1 z.2)
      (fun z => congrArg (· * f (e z).1 (e z).2) (he z))).symm
  rw [pair_E,pair_E] at h
  exact h

lemma separate {s t : Finset ι} {f g : (∀ i, β i) → ℝ}
    (hf : Reads s f) (hg : Reads t g) (h : Disjoint s t) :
    (family D).E (fun x => f x * g x) = (family D).E f * (family D).E g := by
  have H := family_swap D t (fun x _ => f x * g x)
  simp only [Law.const] at H
  rw [H,← Law.mulR]
  apply (family D).cong; intro x
  rw [← Law.mul]
  apply (family D).cong; intro y
  congr 1
  · exact hf _ _ fun i hi => if_neg (disjoint_left.mp h hi)
  · exact hg _ _ fun i hi => if_pos hi

lemma separate_prod {J : Type} (s : Finset J) (U : J → Finset ι)
    (f : J → (∀ i, β i) → ℝ) (hf : ∀ j ∈ s, Reads (U j) (f j))
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j)) :
    (family D).E (fun x => ∏ j ∈ s, f j x) = ∏ j ∈ s, (family D).E (f j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hh : Reads (s.biUnion U) (fun x => ∏ j ∈ s, f j x) := by
      intro x y h
      exact prod_congr rfl fun j hj => hf j (mem_insert_of_mem hj) x y fun k hk =>
        h k (mem_biUnion.mpr ⟨j,hj,hk⟩)
    have hd : Disjoint (U i) (s.biUnion U) := by
      refine disjoint_left.mpr ?_
      intro k hk hk'
      obtain ⟨j,hj,hkj⟩ := mem_biUnion.mp hk'
      exact disjoint_left.mp (ha i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj))) hk hkj
    simp only [prod_insert hi]
    rw [separate D (hf i (mem_insert_self _ _)) hh hd]
    rw [ih (fun j h => hf j (mem_insert_of_mem h))
      (fun j h k hk => ha j (mem_insert_of_mem h) k (mem_insert_of_mem hk))]

end Law

end ProductBr
