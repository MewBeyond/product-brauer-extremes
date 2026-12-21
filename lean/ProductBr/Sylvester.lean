import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic

noncomputable section
open Finset Polynomial
namespace ProductBr.Sylvester

variable {R : Type} [CommRing R] {m n d : ℕ}

/-- Coefficient columns in increasing degree, with the multiples of
the first input placed first as in the library's Sylvester matrix. -/
def col (f g : R[X]) (n j : ℕ) :=
  if j < n then f * X^j else g * X^(j-n)

def table (f g : R[X]) (n d : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => (col f g n j.val).coeff i.val

lemma entry (f : R[X]) (hf : f.natDegree ≤ m) (i j : ℕ) :
    (f * X^j).coeff i = if i ∈ Set.Icc j (j+m) then f.coeff (i-j) else 0 := by
  rw [coeff_mul_X_pow']
  by_cases h : j ≤ i
  · rw [if_pos h]
    split_ifs with he
    · rfl
    apply coeff_eq_zero_of_natDegree_lt
    simp only [Set.mem_Icc] at he
    omega
  simp [Set.mem_Icc,h]

lemma sylvester_table (f g : R[X]) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    sylvester f g m n = table f g n (n+m) := by
  ext i j
  refine Fin.addCases (m:=n) (n:=m) ?_ ?_ j
  · intro j
    simp only [sylvester,table,Matrix.of_apply,Fin.addCases_left,col,Fin.coe_castAdd,
      j.isLt,ite_true,entry f hf]
  intro j
  simp only [sylvester,table,Matrix.of_apply,Fin.addCases_right,col,Fin.coe_natAdd,
    Nat.not_lt.mpr (Nat.le_add_right _ _),ite_false,Nat.add_sub_cancel_left,entry g hg]

end ProductBr.Sylvester
