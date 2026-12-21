import ProductBr.OneVertex

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F) {C : ℝ} {J : Type} [Fintype J] [DecidableEq J]
  (L : PrimeList J) (a : ∀ i, goodPrime (L.p i) S.Q)
variable (s : Finset J) (t : Finset S.V)
  (f : (∀ i, S.board L a i) → ℝ)
  (hr : ∀ x y, (∀ i ∈ s, ∀ v ∈ t, x i v = y i v) → f x = f y)
include hr

theorem switched (hg : S.OneVertex C) (hb : ∀ x, |f x| ≤ 1) :
    |Law.averaged S.U (S.rowLaw L a) (fun r x y => f (S.hybrid L a r x y)) ∅ -
      Law.averaged S.U (S.rowLaw L a) (fun r x y => f (S.hybrid L a r x y)) t| ≤
      t.card * (S.remainder C * exp (∑ i ∈ s, C * L.cost i)) := by
  refine Law.replace_all _ _ _ ?_ t
  intro r v hv x y
  have he : Reads s (S.switchTest L a f r x y v) := by
    intro z w hw
    exact hr _ _ (fun i hi _ _ => by rw [hw i hi])
  simp only [S.switch_left L a f r x y v hv,S.switch_right L a f r x y v]
  exact hg L a s v _ he (fun _ => hb _)

theorem multi_vertex (hg : S.OneVertex C) (hb : ∀ x, |f x| ≤ 1) :
    |S.P.E (fun x => f (fun i => S.actual L a i x)) -
      (Law.family (S.bench L a)).E (fun y => f (fun i => S.ideal L a i (y i)))| ≤
      t.card * (S.remainder C * exp (∑ i ∈ s, C * L.cost i)) := by
  have h1 := S.switched L a s t f hr hg hb
  have he : ∀ x y, f (S.hybrid L a t x y) =
      f (fun i => S.ideal L a i (fun v => y v i)) := by
    intro x y
    refine hr _ _ (fun i hi v hv => ?_)
    simp only [hybrid,ideal,hv,if_true]
  have hz : ∀ x y, f (S.hybrid L a ∅ x y) = f (fun i => S.actual L a i x) := by
    intro x y
    rfl
  simp only [Law.averaged,he,hz,Law.const] at h1
  have ht := Law.transpose (fun v i => (S.site _ (a i)).dist v)
    (fun y => f (fun i => S.ideal L a i (y i)))
  change (Law.family (S.rowLaw L a)).E _ = (Law.family (S.bench L a)).E _ at ht
  rw [← ht]; exact h1

end ProductBr.Study
