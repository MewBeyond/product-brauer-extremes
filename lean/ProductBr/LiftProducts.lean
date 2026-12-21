import ProductBr.TraceLift
import ProductBr.LinearTarget
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section
open Polynomial Finset
namespace ProductBr.Form

variable {K L : Type} [Field K] [Field L] {μ : K} {f g : K[X]}

lemma lift_mul (μ : K) (hf : f ≠ 0) (hg : g ≠ 0) :
    lift μ (f*g) = lift μ f * lift μ g := by
  let k := FractionRing K[X]
  let φ := IsScalarTower.toAlgHom K K[X] k
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  have ht : φ X ≠ 0 := (map_ne_zero_iff φ hi).mpr X_ne_zero
  apply hi
  rw [map_mul]
  have h (p : K[X]) :
      φ (lift μ p) = φ X ^ p.natDegree * aeval (rootTrace μ (φ X)) p := by
    rw [← lift_eval μ p ht,aeval_algHom_apply,aeval_X_left_apply]
  rw [h,h,h,natDegree_mul hf hg,map_mul,pow_add]
  ring

lemma lift_linear (μ t : K) : lift μ (X-C t) = quadratic μ t := by
  rw [lift,natDegree_X_sub_C]
  simp [quadratic,sum_range_succ,coeff_X,coeff_C]
  ring

lemma lift_map (μ : K) (f : K[X]) (φ : K →+* L) :
    (lift μ f).map φ = lift (φ μ) (f.map φ) := by
  simp only [lift,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_add,map_X,map_C,coeff_map,natDegree_map_eq_of_injective φ.injective]

theorem lift_prod {I : Type} (μ : K) (a : I → K) (s : Finset I) :
    lift μ (∏ i ∈ s, (X-C (a i))) = ∏ i ∈ s, quadratic μ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lift]
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,lift_mul μ (X_sub_C_ne_zero _)
      (prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _)),lift_linear,ih]

end ProductBr.Form
