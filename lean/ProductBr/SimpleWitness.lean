import ProductBr.FrameHits
import Mathlib.RingTheory.AdjoinRoot

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ : K}

lemma equation_descent (p : K[X]) (g : K[X] →ₗ[K] V)
    (h : ∀ f, p ∣ f → g f = 0) :
    ∃ w : AdjoinRoot p →ₗ[K] V, ∀ f, w (AdjoinRoot.mk p f) = g f := by
  classical
  obtain ⟨s,hs⟩ := (AdjoinRoot.mk_surjective (g := p)).hasRightInverse
  let W := fun x => g (s x)
  have he : ∀ f, W (AdjoinRoot.mk p f) = g f := by
    intro f
    apply sub_eq_zero.mp
    change g (s (AdjoinRoot.mk p f)) - g f = 0
    rw [← map_sub]
    apply h
    rw [← AdjoinRoot.mk_eq_zero,map_sub,hs,sub_self]
  let w : AdjoinRoot p →ₗ[K] V := {
    toFun := W
    map_add' := by
      intro a b
      obtain ⟨x,rfl⟩ := AdjoinRoot.mk_surjective a
      obtain ⟨y,rfl⟩ := AdjoinRoot.mk_surjective b
      rw [← map_add,he,he,he,map_add]
    map_smul' := by
      intro c x
      obtain ⟨p',rfl⟩ := AdjoinRoot.mk_surjective x
      have e := map_smul (AdjoinRoot.mkₐ p) c p'
      rw [AdjoinRoot.coe_mkₐ] at e
      rw [← e,he,he,map_smul,RingHom.id_apply] }
  exact ⟨w,he⟩

lemma simple_witness (F : Sim J μ) (p : K[X]) [Fact (Irreducible p)]
    {v : V} (hv : v ≠ 0) (h : aeval F.e.toLinearMap p v = 0) :
    Root F (AdjoinRoot.root p) := by
  let g := (LinearMap.applyₗ (R := K) (M₂ := V) v).comp (aeval F.e.toLinearMap).toLinearMap
  have eq : ∀ r s : K[X], g (r*s) = aeval F.e.toLinearMap r (g s) := by
    intro r s
    change aeval F.e.toLinearMap (r*s) v = _
    rw [map_mul,Module.End.mul_apply]
    rfl
  have hp : ∀ f, p ∣ f → g f = 0 := by
    rintro f ⟨r,rfl⟩
    rw [mul_comm,eq,show g p = 0 from h,map_zero]
  obtain ⟨w,hw⟩ := equation_descent p g hp
  have h1 : w 1 = v := by
    rw [← map_one (AdjoinRoot.mk p),hw]
    change aeval F.e.toLinearMap 1 v = v
    rw [map_one]; rfl
  have hm : ∀ (r : K[X]) (y : AdjoinRoot p),
      w (AdjoinRoot.mk p r * y) = aeval F.e.toLinearMap r (w y) := by
    intro r y
    obtain ⟨s,rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← map_mul,hw,hw,eq]
  refine ⟨w,?_,?_⟩
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro y hy
    by_contra hn
    obtain ⟨s,hs⟩ := AdjoinRoot.mk_surjective y⁻¹
    have he := hm s y
    rw [hs,inv_mul_cancel₀ hn,h1,hy,map_zero] at he
    exact hv he
  · intro x
    rw [← AdjoinRoot.mk_X,hm,aeval_X]
    rfl

def adj_enum [Fintype K] (p : K[X]) (hp : p ≠ 0) : Fintype (AdjoinRoot p) :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasis hp).basis.equivFun.symm.toEquiv

end ProductBr.Form
