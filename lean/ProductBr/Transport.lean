import ProductBr.Align

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (J : Form K V) [Fintype V] [Fintype K]

variable {U : Type} [AddCommGroup U] [Module K U]
  (f g : U →ₗ[K] V) (hf : Function.Injective f) (hg : Function.Injective g)

include hf hg in
theorem improve (h : ∀ x y, J.B (f x) (f y) = J.B (g x) (g y))
    {x : U} (hne : f x ≠ g x) :
    ∃ k : J.Sim 1, k.e (f x) = g x ∧ ∀ i, f i = g i → k.e (f i) = g i := by
  let S := (LinearMap.eqLocus f g).map f
  have h1 : f x ∉ S := by
    intro he
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp he
    obtain rfl := hf he
    exact hne (LinearMap.mem_eqLocus.mp hu)
  have h2 : g x ∉ S := by
    intro he
    obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp he
    have ht := LinearMap.mem_eqLocus.mp hu
    obtain rfl := hg (ht.symm.trans he)
    exact hne ht
  have h3 : ∀ z ∈ S, J.B (f x) z = J.B (g x) z := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hz
    rw [h,LinearMap.mem_eqLocus.mp hu]
  obtain ⟨k,_,hk,he⟩ := J.align h1 h2 h3
  exact ⟨k,hk,fun i hi => (he (f i) (Submodule.mem_map.mpr
    ⟨i,LinearMap.mem_eqLocus.mpr hi,rfl⟩)).trans hi⟩

end ProductBr.Form
