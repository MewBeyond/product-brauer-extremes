import ProductBr.Transvections
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (J : Form K V)

def toDual : V →ₗ[K] V →ₗ[K] K where
  toFun v := {
    toFun := J.B v
    map_add' := J.addR v
    map_smul' := fun c w => J.smulR c v w }
  map_add' := fun v w => LinearMap.ext (J.add v w)
  map_smul' := fun c v => LinearMap.ext (J.smul c v)

lemma toDual_inj : Function.Injective J.toDual := by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  apply J.perfect x
  exact fun y => DFunLike.congr_fun (LinearMap.mem_ker.mp hx) y

variable [Fintype V] {S : Submodule K V} {x y : V}

lemma toDual_onto : Function.Surjective J.toDual := by
  letI : Module.Finite K V := Module.Finite.of_finite
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp J.toDual_inj
  rw [Module.finrank_linearMap K K V K,Module.finrank_self,mul_one]

lemma outside (hx : x ∉ S) :
    ∃ u : V, J.B u x ≠ 0 ∧ ∀ z ∈ S, J.B u z = 0 := by
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨u,rfl⟩ := J.toDual_onto f
  exact ⟨u,hf,fun z hz => LinearMap.mem_ker.mp (hk hz)⟩

lemma shared (hx : x ∉ S) (hy : y ∉ S) :
    ∃ u : V, J.B u x ≠ 0 ∧ J.B u y ≠ 0 ∧ ∀ z ∈ S, J.B u z = 0 := by
  obtain ⟨u,hx,hu⟩ := J.outside hx
  obtain ⟨v,hy,hv⟩ := J.outside hy
  by_cases h1 : J.B u y = 0
  · by_cases h2 : J.B v x = 0
    · refine ⟨u+v,by rwa [J.add,h2,add_zero],by rwa [J.add,h1,zero_add],?_⟩
      exact fun z hz => by rw [J.add,hu z hz,hv z hz,add_zero]
    exact ⟨v,h2,hy,hv⟩
  exact ⟨u,hx,h1,hu⟩

end ProductBr.Form
