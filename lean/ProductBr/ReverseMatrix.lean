import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section
open Polynomial
namespace ProductBr.Form

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
  (A B : Matrix ι ι K) (μ : K)

lemma subst_matrix :
    (compRingHom (C μ * X)).mapMatrix B.charmatrix =
      (C μ * X) • (1 : Matrix ι ι K[X]) - (C : K →+* K[X]).mapMatrix B := by
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.charmatrix_apply,map_sub]
  by_cases h : i = j
  · subst j; simp [compRingHom]
  simp [h,compRingHom]

lemma const_matrix :
    (C : K →+* K[X]).mapMatrix (μ • (1 : Matrix ι ι K)) = C μ • 1 := by
  ext i j
  by_cases h : i = j
  · subst j; simp
  simp [h]

lemma product_matrix (h : B * A = μ • (1 : Matrix ι ι K)) :
    (compRingHom (C μ * X)).mapMatrix B.charmatrix * C.mapMatrix A =
      (-C μ) • (1 - (X : K[X]) • C.mapMatrix A) := by
  rw [subst_matrix,sub_mul,Matrix.smul_mul,one_mul,← map_mul,h,const_matrix,
      smul_sub,smul_smul,neg_smul,neg_mul,neg_smul]
  abel

lemma product_det (h : B * A = μ • (1 : Matrix ι ι K)) :
    B.charpoly.comp (C μ * X) * C A.det = (-C μ) ^ Fintype.card ι * A.charpoly.reverse := by
  have e := congrArg Matrix.det (product_matrix A B μ h)
  rw [Matrix.det_mul,← RingHom.map_det,← RingHom.map_det,Matrix.det_smul] at e
  rw [Matrix.reverse_charpoly]
  exact e

end ProductBr.Form
