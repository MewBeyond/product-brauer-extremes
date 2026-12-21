import ProductBr.Layout

noncomputable section
open Finset Polynomial
namespace ProductBr.Family.Arithmetic

variable {G : Family} {i : ℕ} {X : G.Extension i} (D : Arithmetic X) (H : Layout G)

/-- Independent uniform sampling with replacement, even at equal types. -/
def run : Study G.d G.bad where
  Q := G.Q i
  hQ := by have := G.enough i; unfold Family.d at this; omega
  large := G.good i
  hd := by unfold Family.d; omega
  V := H.V
  E := H.E
  graph := H.graph
  Ω v := X.Param (H.type v)
  U v := Law.uniform (X.Param (H.type v))
  g v := G.g (H.type v)
  positive v := G.positive _
  bounded v := G.bound _
  A := D.A
  σ := D.σ
  faithful := D.faithful
  roots v := D.roots (H.type v)
  weil v := D.weil (H.type v)
  order e := D.B (H.type (H.graph.l e)) (H.type (H.graph.r e))
  formula e := D.artinTate _ _
  site := D.repeatSite H

def presentation : (D.run H).Presentation where
  f v := D.fstar (H.type v)
  split v := D.split (H.type v)

theorem point (x : (D.run H).sample) :
    (D.run H).P.w x = ∏ v, (Fintype.card (X.Param (H.type v)) : ℝ)⁻¹ := by
  rfl

theorem total_factors (e : H.E) (x : (D.run H).sample) (r : ℕ) :
    r ∈ (D.run H).factors none e x ↔
      Nat.Prime r ∧ r ∣ D.B (H.type (H.graph.l e)) (H.type (H.graph.r e))
        (x (H.graph.l e)) (x (H.graph.r e)) := by
  rw [Study.factors,Nat.mem_primeFactors]
  exact and_congr_right fun _ => and_iff_left (D.positive _ _ _ _).ne'

theorem includes_p (e : H.E) (x : (D.run H).sample) :
    G.p ∈ (D.run H).factors none e x ↔ G.p ∣ (D.run H).B e x := by
  rw [D.total_factors]
  exact and_iff_right G.prime_power.1

end ProductBr.Family.Arithmetic
