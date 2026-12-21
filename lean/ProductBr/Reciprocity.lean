import ProductBr.ScaleDet
import ProductBr.Adjoint
import ProductBr.ReverseMatrix

noncomputable section
open Polynomial Module
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V}
  [Fintype K] [Fintype V] {μ : K} {g : ℕ}

theorem reciprocal (f : J.Sim μ) (h : μ ≠ 0) (hd : finrank K V = 2*g) :
    f.e.toLinearMap.charpoly.comp (C μ * X) =
      C (μ^g) * reflect (2*g) f.e.toLinearMap.charpoly := by
  classical
  letI : Module.Finite K V := Module.Finite.of_finite
  let e := Module.finBasis K V
  let A := LinearMap.toMatrix e e f.e.toLinearMap
  let B := LinearMap.toMatrix e e (μ • f.e.symm.toLinearMap)
  have hm : B * A = μ • 1 := by
    have hs : (μ • f.e.symm.toLinearMap).comp f.e.toLinearMap = μ • LinearMap.id :=
      LinearMap.ext fun x => by simp
    unfold A B
    rw [← LinearMap.toMatrix_comp,hs,map_smul,LinearMap.toMatrix_id]
  have he := product_det A B μ hm
  unfold A B at he
  rw [LinearMap.charpoly_toMatrix,adjoint_charpoly,LinearMap.det_toMatrix,multiplier_det f h,
      LinearMap.charpoly_toMatrix,Fintype.card_fin,Polynomial.reverse,
      LinearMap.charpoly_natDegree,hd,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at he
  have he' : (-C μ)^(2*g) = C (μ^g) * C (μ^g) := by
    rw [pow_mul,neg_sq,← pow_mul,Nat.mul_comm,pow_mul,sq,map_pow]
  rw [he',mul_assoc] at he
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ h)) ((mul_comm _ _).trans he)

end ProductBr.Form
