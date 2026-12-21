import ProductBr.Factors
import ProductBr.Witt

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

variable {K : Type} [Field K]

/-- The polynomial Z^d f(Z + μ/Z), with denominators cleared termwise. -/
def lift (μ : K) (f : K[X]) : K[X] :=
  ∑ i ∈ range (f.natDegree + 1),
    C (f.coeff i) * (X^2 + C μ)^i * X^(f.natDegree-i)

lemma lift_eval {L : Type} [Field L] [Algebra K L] (μ : K) (f : K[X]) {a : L} (ha : a ≠ 0) :
    aeval a (lift μ f) = a^f.natDegree * aeval (rootTrace μ a) f := by
  unfold lift
  rw [map_sum,aeval_eq_sum_range (rootTrace μ a),mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ f.natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : a^2 + algebraMap K L μ = rootTrace μ a * a := by
    rw [rootTrace,add_mul,div_mul_cancel₀ _ ha,sq]
  rw [map_mul,map_mul,map_pow,map_add,map_pow,aeval_C,aeval_X,aeval_C,map_pow,aeval_X,
    Algebra.smul_def,he,mul_pow,← mul_assoc,mul_assoc _ (a^i),← pow_add,Nat.add_sub_of_le h]
  ring

lemma lift_zero (μ : K) {f : K[X]} (hf : f.Monic) :
    eval 0 (lift μ f) = μ ^ f.natDegree := by
  rw [lift,eval_finset_sum,sum_eq_single_of_mem f.natDegree (mem_range.mpr (Nat.lt_succ_self _))]
  · simp [hf.coeff_natDegree]
  intro i hi hne
  have hu : f.natDegree-i ≠ 0 := by have := mem_range.mp hi; omega
  simp [zero_pow hu]

lemma lift_top (μ : K) {f : K[X]} (hf : f.Monic) :
    (lift μ f).coeff (2 * f.natDegree) = 1 := by
  rw [lift,finset_sum_coeff,sum_eq_single_of_mem f.natDegree
    (mem_range.mpr (Nat.lt_succ_self _))]
  · simp only [hf.coeff_natDegree,map_one,one_mul,tsub_self,pow_zero,mul_one]
    have h := ((monic_X_pow_add_C μ (by decide : 2 ≠ 0)).pow f.natDegree).coeff_natDegree
    rw [natDegree_pow,natDegree_X_pow_add_C,mul_comm] at h
    exact h
  intro i hi hne
  rw [mul_assoc,coeff_C_mul]
  apply mul_eq_zero_of_right
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_mul (pow_ne_zero _ (monic_X_pow_add_C μ (by decide : 2 ≠ 0)).ne_zero)
    (pow_ne_zero _ X_ne_zero),natDegree_pow,natDegree_X_pow_add_C,natDegree_X_pow]
  have := mem_range.mp hi
  omega

end ProductBr.Form
