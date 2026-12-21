import ProductBr.EvalRow

noncomputable section
open Finset Polynomial
namespace ProductBr.Sylvester

variable {R : Type} [CommRing R] {m n d : ℕ}

lemma deg (f g : R[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (j : Fin (n+m)) :
    (col f g n j.val).natDegree < n+m := by
  rw [col]
  split_ifs with h
  · apply lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add hf (natDegree_X_pow_le _)))
    omega
  apply lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add hg (natDegree_X_pow_le _)))
  omega

def moved (f g : R[X]) (a : R) (n d : ℕ) :=
  table f ((X - C a) * g) (n+1) (d+1) * stair a n (d+1)

lemma head (f g : R[X]) (a : R) (n : ℕ) (i : Fin (d+1)) :
    moved f g a n d i 0 = f.coeff i.val := by
  rw [moved,col_zero]
  simp [table,col]

lemma next (f g : R[X]) (a : R) (n : ℕ) (i : Fin (d+1)) (j : Fin d) :
    moved f g a n d i j.succ = ((X-C a) * col f g n j.val).coeff i.val := by
  rw [moved,col_next]
  simp only [table,Matrix.of_apply,col,Fin.val_succ,Fin.coe_castSucc]
  by_cases h : j.val < n
  · simp only [h,ite_true,Nat.succ_lt_succ_iff,Nat.lt_succ_of_lt h]
    rw [sub_mul,coeff_sub,coeff_C_mul,pow_succ',← mul_assoc, mul_comm f X,mul_assoc,
      mul_comm _ a]
  simp only [h,ite_false,sub_zero,Nat.succ_lt_succ_iff,Nat.add_sub_add_right,mul_assoc]

lemma minor (f g : R[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (a : R) :
    ((valueRow a (n+m)) * moved f g a n (n+m)).submatrix Fin.succ Fin.succ =
      stair a (n+m) (n+m) * table f g n (n+m) := by
  ext i j
  rw [Matrix.submatrix_apply,value_next,next,Fin.val_succ,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul]
  exact (row_next _ _ i j (col f g n j.val).coeff (fun _ => rfl)
    (coeff_eq_zero_of_natDegree_lt (deg f g hf hg j))).symm

lemma step (f g : R[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (a : R) :
    (table f ((X-C a)*g) (n+1) ((n+1)+m)).det =
      eval a f * (table f g n (n+m)).det := by
  let M := moved f g a n (n+m)
  have h : ∀ j : Fin (n+m), (valueRow a (n+m) * M) 0 j.succ = 0 := by
    intro j
    have hi : ((X-C a)*col f g n j.val).natDegree ≤ n+m :=
      natDegree_mul_le.trans (by have := deg f g hf hg j; have := natDegree_X_sub_C_le a; omega)
    rw [value_eval a M j.succ hi (fun i => next f g a n i j)]
    simp
  have h' := expand _ h
  change _ = _ * ((valueRow a (n+m) * moved f g a n (n+m)).submatrix _ _).det at h'
  rw [value_eval a M 0 (hf.trans (Nat.le_add_left m n)) (head f g a n),
    minor f g hf hg a,Matrix.det_mul,Matrix.det_mul,value_det,one_mul,stair_det,one_mul] at h'
  rw [Nat.succ_add]
  simpa only [M,moved,Matrix.det_mul,stair_det,mul_one] using h'

end ProductBr.Sylvester
