import ProductBr.Sylvester
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section
open Finset Polynomial
namespace ProductBr.Sylvester

variable {R : Type} [CommRing R] {n d : ℕ}

def stair (a : R) (n d : ℕ) : Matrix (Fin d) (Fin d) R :=
  1 - Matrix.of fun i j => if i.val < n ∧ j.val = i.val + 1 then a else 0

lemma stair_det (a : R) (n d : ℕ) : (stair a n d).det = 1 := by
  have h : (stair a n d).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    rw [stair,Matrix.sub_apply,Matrix.one_apply_ne hij.ne',Matrix.of_apply,if_neg,sub_zero]
    omega
  rw [Matrix.det_of_upperTriangular h]
  simp [stair]

lemma col_zero (a : R) (n : ℕ) (M : Matrix (Fin (d+1)) (Fin (d+1)) R)
    (i : Fin (d+1)) : (M * stair a n (d+1)) i 0 = M i 0 := by
  rw [stair,mul_sub,mul_one,Matrix.sub_apply,Matrix.mul_apply]
  simp

lemma col_next (a : R) (n : ℕ) (M : Matrix (Fin (d+1)) (Fin (d+1)) R)
    (i : Fin (d+1)) (j : Fin d) :
    (M * stair a n (d+1)) i j.succ =
      M i j.succ - if j.val < n then M i j.castSucc * a else 0 := by
  rw [stair,mul_sub,mul_one,Matrix.sub_apply,Matrix.mul_apply,
    sum_eq_single_of_mem j.castSucc (mem_univ _)]
  · simp
  intro k _ hk
  have h : j.val ≠ k.val := fun h => hk ((Fin.ext h.symm) : k = j.castSucc)
  simp [h]

lemma row_next (a : R) (M : Matrix (Fin d) (Fin d) R)
    (i j : Fin d) (f : ℕ → R) (hf : ∀ k : Fin d, M k j = f k.val)
    (hz : f d = 0) :
    (stair a d d * M) i j = f i.val - a * f (i.val+1) := by
  rw [stair,sub_mul,one_mul,Matrix.sub_apply,hf,Matrix.mul_apply]
  by_cases h : i.val + 1 < d
  · rw [sum_eq_single_of_mem (⟨i.val+1,h⟩ : Fin d) (mem_univ _)]
    · simp [hf]
    intro k _ hk
    have he : k.val ≠ i.val+1 := fun e => hk (Fin.ext e)
    simp [he]
  have he : i.val+1=d := by omega
  have hn : ∀ k : Fin d, k.val ≠ d := fun k => k.isLt.ne
  simp [he,hz,hn]

end ProductBr.Sylvester
