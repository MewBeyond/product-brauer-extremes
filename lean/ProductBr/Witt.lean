import ProductBr.Transport

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (J : Form K V) [Fintype V] [Fintype K]

/-- Choose a symplectic map with a maximum number of agreements.
If one vector is missed, one or two transvections extend the agreement,
including when the restricted form is degenerate. -/
theorem extend : J.Witt := by
  classical
  intro U _ _ f g hf hg h
  letI : Fintype U := Fintype.ofInjective f hf
  let agreements := fun k : J.Sim 1 => univ.filter (fun i => k.e (f i) = g i)
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun k => (agreements k).card) univ_nonempty
  refine ⟨r,?_⟩
  intro i
  by_contra hne
  let p := r.e.toLinearMap.comp f
  have hp : Function.Injective p := r.e.injective.comp hf
  have hj : ∀ x y, J.B (p x) (p y) = J.B (g x) (g y) := by
    intro x y
    change J.B (r.e (f x)) (r.e (f y)) = _
    rw [r.sim,one_mul,h]
  obtain ⟨k,hk,he⟩ := J.improve p g hp hg hj (x:=i) hne
  have hs : agreements r ⊂ agreements (r.post k) := by
    constructor
    · exact fun x hx => mem_filter.mpr ⟨mem_univ _,he x (mem_filter.mp hx).2⟩
    intro he'
    have hi : i ∈ agreements (r.post k) := mem_filter.mpr ⟨mem_univ _,hk⟩
    exact hne (mem_filter.mp (he' hi)).2
  exact (card_lt_card hs).not_ge (hr _ (mem_univ _))

end ProductBr.Form
