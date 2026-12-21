import ProductBr.Law

noncomputable section
open Finset
namespace ProductBr.Law

open scoped Classical

variable {Ω Λ ι : Type} [Fintype Ω] [Fintype Λ] (P : Law Ω)

def map (f : Ω → Λ) : Law Λ where
  w y := P.pr (fun x => f x = y)
  nn _ := P.pr_nn _
  total := by
    unfold pr
    rw [← P.sum univ (fun i x => bit (f x = i))]
    simp [bit]

@[simp] lemma map_E (g : Ω → Λ) (f : Λ → ℝ) :
    (P.map g).E f = P.E fun x => f (g x) := by
  change (∑ y, P.E (fun x => bit (g x = y)) * f y) = _
  simp_rw [← P.mulR]
  rw [← P.sum univ (fun i x => bit (g x = i) * f i)]
  simp [bit]

lemma map_pr (g : Ω → Λ) (A : Λ → Prop) :
    (P.map g).pr A = P.pr fun x => A (g x) := P.map_E _ _

lemma map_ext {P Q : Law Ω} (h : ∀ f, P.E f = Q.E f) : P = Q := by
  apply Law.ext; intro i
  rw [← P.pr_atom i,← Q.pr_atom i]
  exact h _

@[simp] lemma map_id : P.map id = P := map_ext fun f => P.map_E id f

lemma map_map {B : Type} [Fintype B] (f : Ω → Λ) (g : Λ → B) :
    (P.map f).map g = P.map (fun x => g (f x)) := by
  apply map_ext; intro h; simp only [map_E]

def pair (Q : Law Λ) : Law (Ω × Λ) where
  w z := P.w z.1 * Q.w z.2
  nn z := mul_nonneg (P.nn z.1) (Q.nn z.2)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,Q.total,mul_one,P.total]

lemma pair_E (Q : Law Λ) (f : Ω × Λ → ℝ) :
    (P.pair Q).E f = P.E fun x => Q.E fun y => f (x,y) := by
  simp only [E,pair,Fintype.sum_prod_type,mul_sum,mul_assoc]

lemma swap (Q : Law Λ) (f : Ω → Λ → ℝ) :
    P.E (fun x => Q.E (fun y => f x y)) =
      Q.E (fun y => P.E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)

lemma pair_mul (Q : Law Λ) (f : Ω → ℝ) (g : Λ → ℝ) :
    (P.pair Q).E (fun z => f z.1 * g z.2) = P.E f * Q.E g := by
  simp only [pair_E,Q.mul,P.mulR]

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  w _ := (Fintype.card Ω : ℝ)⁻¹
  nn _ := by positivity
  total := by
    simp [Fintype.card_ne_zero]

lemma uniform_pr [Nonempty Ω] (A : Ω → Prop) [DecidablePred A] :
    (uniform Ω).pr A = (univ.filter A).card / (Fintype.card Ω : ℝ) := by
  change (∑ i, (Fintype.card Ω : ℝ)⁻¹ * bit (A i)) = _
  rw [← mul_sum,sum_bit,div_eq_inv_mul]

section
variable [Fintype ι] [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)]

def family (D : ∀ i, Law (β i)) : Law (∀ i, β i) where
  w x := ∏ i, (D i).w (x i)
  nn x := prod_nonneg fun i _ => (D i).nn _
  total := by
    rw [← Fintype.prod_sum (fun i x => (D i).w x)]
    simp [Law.total]

lemma family_E (D : ∀ i, Law (β i)) (f : ∀ i, β i → ℝ) :
    (family D).E (fun x => ∏ i, f i (x i)) = ∏ i, (D i).E (f i) := by
  simp only [E,family,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (D i).w x * f i x)).symm

lemma family_pr (D : ∀ i, Law (β i)) (A : ∀ i, β i → Prop) :
    (family D).pr (fun x => ∀ i, A i (x i)) = ∏ i, (D i).pr (A i) := by
  rw [pr]
  have e : (fun x : ∀ i, β i => bit (∀ i, A i (x i))) =
      (fun x : ∀ i, β i => ∏ i, bit (A i (x i))) := by
    ext x; simpa using bit_prod univ (fun i => A i (x i))
  rw [e]
  exact family_E D (fun i x => bit (A i x))

lemma family_map {γ : ι → Type} [∀ i, Fintype (γ i)]
    (D : ∀ i, Law (β i)) (f : ∀ i, β i → γ i) :
    (family D).map (fun x i => f i (x i)) = family (fun i => (D i).map (f i)) := by
  apply Law.ext
  intro y
  change (family D).pr (fun x => (fun i => f i (x i)) = y) =
    ∏ i, (D i).pr fun x => f i x = y i
  rw [← family_pr D (fun i x => f i x = y i)]
  exact pr_cong _ fun _ => funext_iff

end

end ProductBr.Law
