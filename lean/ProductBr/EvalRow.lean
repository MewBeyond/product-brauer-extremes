import ProductBr.Stair

noncomputable section
open Finset Polynomial
namespace ProductBr.Sylvester

variable {R : Type} [CommRing R] {d : ℕ}

def valueRow (a : R) (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) R :=
  Matrix.updateRow 1 0 fun j => a^j.val

lemma value_det (a : R) (d : ℕ) : (valueRow a d).det = 1 := by
  have h : (valueRow a d).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    rw [valueRow,Matrix.updateRow_ne (show i ≠ 0 from (lt_of_le_of_lt (Fin.zero_le _) hij).ne'),Matrix.one_apply_ne hij.ne']
  rw [Matrix.det_of_upperTriangular h]
  refine prod_eq_one fun i _ => ?_
  by_cases h : i = 0
  · simp [valueRow,h]
  rw [valueRow,Matrix.updateRow_ne h,Matrix.one_apply_eq]

lemma value_eval (a : R) (M : Matrix (Fin (d+1)) (Fin (d+1)) R)
    (j : Fin (d+1)) {p : R[X]} (hp : p.natDegree ≤ d)
    (h : ∀ i, M i j = p.coeff i.val) : (valueRow a d * M) 0 j = eval a p := by
  rw [Matrix.mul_apply,eval_eq_sum_range' (Nat.lt_succ_of_le hp),← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [valueRow,Matrix.updateRow_self,h,mul_comm]

lemma value_next (a : R) (M : Matrix (Fin (d+1)) (Fin (d+1)) R)
    (i : Fin d) (j : Fin (d+1)) : (valueRow a d * M) i.succ j = M i.succ j := by
  rw [Matrix.mul_apply]
  simp [valueRow,Matrix.one_apply]

lemma expand (M : Matrix (Fin (d+1)) (Fin (d+1)) R)
    (h : ∀ j : Fin d, M 0 j.succ = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [h]

end ProductBr.Sylvester
