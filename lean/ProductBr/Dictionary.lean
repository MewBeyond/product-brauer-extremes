import ProductBr.StudyWord
import ProductBr.Integral

noncomputable section
open Finset Polynomial
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F)

/-- An integral presentation of the already indexed real Weil traces. -/
structure Presentation where
  f : ∀ v, S.Ω v → ℤ[X]
  split (v : S.V) (x : S.Ω v) : Surface.Lists (S.roots v x) (f v x)

namespace Presentation

variable {S} (D : S.Presentation) (e : S.E) (x : S.sample)

abbrev left := D.f (S.graph.l e) (x _)
abbrev right := D.f (S.graph.r e) (x _)

/-- Library determinant with increasing rows and the paper's sign. -/
def R : ℤ := resultant (D.right e x) (D.left e x)

lemma sign : (D.R e x:ℂ) = S.σ (S.res e x) :=
  (D.split _ (x _)).result (D.split _ (x _)) S.σ

lemma vanishes : D.R e x = 0 ↔ S.res e x = 0 :=
  (D.split _ (x (S.graph.l e))).detect (D.split _ (x (S.graph.r e))) S.faithful

theorem order (h : D.R e x ≠ 0) :
    (S.B e x:ℤ) = D.R e x ^ 2 ∧
    (S.B e x:ℤ) = resultant (D.left e x) (D.right e x) ^ 2 :=
  Surface.integral_order _ _ (by have := S.hQ; omega) S.faithful
    (S.formula e (x _) (x _)) (D.split _ _) (D.split _ _) h

def common {p : ℕ} (hp : goodPrime p S.Q) (b : Bool) : Prop :=
  let K := (S.site p hp).K
  ∃ t : K, ((D.left e x).map (Int.castRingHom K)).IsRoot t ∧
    ((D.right e x).map (Int.castRingHom K)).IsRoot t ∧ Quadratic.mark b (S.Q:K) t

theorem local_mark {p : ℕ} (hp : goodPrime p S.Q) (b : Bool) :
    S.localHit p hp (some b) e x ↔ D.common e x hp b := by
  let Z := S.site p hp
  have h := Surface.mark (Z.multiplier hp) (Z.reduction _ (x (S.graph.l e)))
    (Z.reduction _ (x (S.graph.r e))) b
  refine h.trans ?_
  exact exists_congr fun t => and_congr
    ((D.split _ _).test Z.emb Z.red t).symm
    (and_congr ((D.split _ _).test Z.emb Z.red t).symm Iff.rfl)

theorem marked (p : ℕ) (b : Bool) :
    p ∈ S.factors (some b) e x ↔
      D.R e x ≠ 0 ∧ ∃ hp : goodPrime p S.Q, D.common e x hp b := by
  classical
  simp only [ne_eq,vanishes]
  constructor
  · intro h
    obtain ⟨-,hn,hp,he⟩ := mem_filter.mp h
    exact ⟨hn,hp,(D.local_mark e x hp b).mp he⟩
  rintro ⟨hn,hp,he⟩
  exact (S.local_iff e x hn hp _).mp ((D.local_mark e x hp b).mpr he)

end Presentation

end ProductBr.Study
