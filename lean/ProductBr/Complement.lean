import ProductBr.Witt
import ProductBr.PlaneCounts

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype K] [Fintype V] {J : Form K V} {μ : K}

/-- Move the image of the first plane back to the plane by a symplectic
map. Restriction then gives a similitude of the orthogonal complement. -/
theorem complement (hm : μ ≠ 0) (g : Sim J.plusPlane μ) : Nonempty (Sim J μ) := by
  obtain ⟨a⟩ := Plane.hasSim hm
  let i := LinearMap.inl K (K × K) V
  have hi : Function.Injective i := LinearMap.inl_injective
  have h : ∀ x y, J.plusPlane.B (g.e (i x)) (g.e (i y)) =
      J.plusPlane.B (i (a.e x)) (i (a.e y)) := by
    intro x y
    rw [g.sim]
    simp only [i,LinearMap.inl_apply,plusPlane,zero,add_zero,a.sim]
  obtain ⟨k,hk⟩ := J.plusPlane.extend (g.e.toLinearMap.comp i) (i.comp a.e.toLinearMap)
    (g.e.injective.comp hi) (hi.comp a.e.injective) h
  let b := g.post k
  have ha : ∀ x, b.e (x,0) = (a.e x,0) := hk
  have hb : ∀ y, (b.e (0,y)).1 = 0 := by
    intro y
    apply (plane K).perfect
    intro z
    obtain ⟨x,rfl⟩ := a.e.surjective z
    have e := b.sim (0,y) (x,0)
    rw [ha] at e
    simpa only [plusPlane,zero,zeroR,add_zero,mul_zero] using e
  let r := (LinearMap.snd K (K × K) V).comp
    (b.e.toLinearMap.comp (LinearMap.inr K (K × K) V))
  have hr : ∀ x y, J.B (r x) (r y) = μ * J.B x y := by
    intro x y
    have e := b.sim (0,x) (0,y)
    simp only [plusPlane,hb,zero,zero_add] at e
    exact e
  have hri : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact J.perfect x fun y => (mul_eq_zero.mp (show μ * J.B x y = 0 by
      rw [← hr,hx,J.zero])).resolve_left hm
  exact ⟨⟨LinearEquiv.ofBijective r ⟨hri,Finite.injective_iff_surjective.mp hri⟩,hr⟩⟩

end ProductBr.Form
