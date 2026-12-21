import ProductBr.FixedSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
open Module
namespace ProductBr.Form.fullFix

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {J : Form K V} {μ : K} {f : J.Sim μ} (h : fullFix f)

theorem isotropic (hu : μ ≠ 1) {x y : V} (hx : x ∈ fixed f) (hy : y ∈ fixed f) :
    J.B x y = 0 := by
  have e := f.sim x y
  rw [(mem_fixed _).mp hx,(mem_fixed _).mp hy] at e
  by_contra hn
  exact hu (mul_right_cancel₀ hn (e.symm.trans (one_mul _).symm))

include h

theorem half [Fintype V] (hu : μ ≠ 1) :
    2 * finrank K (fixed f) = finrank K V := by
  let S := fixed f
  let p := S.subtype.dualMap.comp J.toDual
  have hp : Function.Surjective p :=
    (LinearMap.dualMap_surjective_of_injective S.subtype_injective).comp J.toDual_onto
  have he : LinearMap.ker p = S := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · exact fun hz => h x fun z hz' => DFunLike.congr_fun hz (⟨z,hz'⟩ : S)
    intro hx
    exact LinearMap.ext (fun y => isotropic hu hx y.property)
  letI : Module.Finite K V := Module.Finite.of_finite
  have e := p.finrank_range_add_finrank_ker
  rw [he,LinearMap.range_eq_top.mpr hp,finrank_top,Subspace.dual_finrank_eq] at e
  rw [two_mul]
  exact e

theorem other [Fintype V] (hu : μ ≠ 1) {W : Submodule K V} (hw : IsCompl (fixed f) W) :
    finrank K W = finrank K V / 2 := by
  letI : Module.Finite K V := Module.Finite.of_finite
  have he := ((fixed f).prodEquivOfIsCompl W hw).finrank_eq
  rw [finrank_prod] at he
  have := h.half hu
  omega

end ProductBr.Form.fullFix
