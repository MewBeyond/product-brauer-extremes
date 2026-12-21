import ProductBr.DualVector
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {J : Form K V} {μ : K}

theorem dual_charpoly [Module.Finite K V] (p : V →ₗ[K] V) :
    p.dualMap.charpoly = p.charpoly := by
  classical
  let e := Module.Free.chooseBasis K V
  have he : LinearMap.toMatrix e.dualBasis e.dualBasis p.dualMap =
      (LinearMap.toMatrix e e p).transpose := by
    ext i j
    rw [Matrix.transpose_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,
        Module.Basis.dualBasis_repr,LinearMap.dualMap_apply,Module.Basis.dualBasis_apply]
  rw [← LinearMap.charpoly_toMatrix p.dualMap e.dualBasis,
      ← LinearMap.charpoly_toMatrix p e,he,Matrix.charpoly_transpose]

theorem adjoint_charpoly [Fintype V] (f : J.Sim μ) :
    (μ • f.e.symm.toLinearMap).charpoly = f.e.toLinearMap.charpoly := by
  letI : Module.Finite K V := Module.Finite.of_finite
  let e := LinearEquiv.ofBijective J.toDual ⟨J.toDual_inj,J.toDual_onto⟩
  have h : e.conj (μ • f.e.symm.toLinearMap) = f.e.toLinearMap.dualMap := by
    ext x y
    obtain ⟨z,rfl⟩ := e.surjective x
    change e ((μ • f.e.symm.toLinearMap) (e.symm (e z))) y = _
    rw [LinearEquiv.symm_apply_apply]
    change J.B (μ • f.e.symm z) y = J.B z (f.e y)
    have he := f.sim (f.e.symm z) y
    rw [LinearEquiv.apply_symm_apply] at he
    rw [J.smul,he]
  rw [← e.charpoly_conj,h,dual_charpoly]

end ProductBr.Form
