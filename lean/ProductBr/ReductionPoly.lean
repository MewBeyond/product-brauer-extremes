import ProductBr.RealPolynomial
import ProductBr.Integral
import ProductBr.Site
import ProductBr.LiftProducts

noncomputable section
open Polynomial Finset
namespace ProductBr.Site

variable {A V : Type} [CommRing A] {Ω : V → Type} {g : V → ℕ}
  {T : ∀ v, Ω v → Fin (g v) → A} {Q p : ℕ} (Z : Site T Q p)

theorem reduction_poly (hp : goodPrime p Q) (v : V) (x : Ω v) (f : ℤ[X])
    (hs : Surface.Lists (T v x) f) :
    f.map (Int.castRingHom Z.K) =
      Form.tracePoly (Z.matrix v x) (Z.multiplier hp) (Z.dim v) := by
  have he : (f.map (Int.castRingHom Z.K)).map Z.emb =
      ∏ i, (X - C (Z.red (T v x i))) := by
    rw [Polynomial.map_map,RingHom.ext_int (Z.emb.comp (Int.castRingHom Z.K))
      (Int.castRingHom Z.L)]
    exact hs.push Z.red
  apply Form.trace_unique
  · rw [← natDegree_map_eq_of_injective Z.emb.injective,he,Sylvester.degree,
      card_univ,Fintype.card_fin]
  apply Polynomial.map_injective Z.emb Z.emb.injective
  rw [Form.lift_map,he,Form.lift_prod]
  exact Z.reduction v x

end ProductBr.Site
