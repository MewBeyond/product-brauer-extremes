import ProductBr.Experiment
import ProductBr.CharTest
import ProductBr.FromOne

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Family.Arithmetic

variable {G : Family} {i : ℕ} {X : G.Extension i} (D : Arithmetic X)

/-- Single-type, single-modulus Frobenius estimate. A test on matrices
is required to be constant on each characteristic-polynomial fibre. -/
def Equidistributed (C : ℝ) : Prop :=
  ∀ (j : G.J) {ι : Type} [Fintype ι] [DecidableEq ι] (L : PrimeList ι)
    (a : ∀ k, goodPrime (L.p k) (G.Q i))
    (f : (∀ k, (D.site (L.p k) (a k)).draw j) → ℝ),
    (∀ x, |f x| ≤ 1) →
    (∀ x y, (∀ k, (x k).e.toLinearMap.charpoly = (y k).e.toLinearMap.charpoly) → f x = f y) →
    |(Law.uniform (X.Param j)).E (fun t => f fun k => (D.site _ (a k)).matrix j t) -
      (Law.family fun k => (D.site _ (a k)).dist j).E f| ≤
      C * (L.modulus:ℝ)^C / √(G.Q i)

variable (j : G.J) {ι : Type} [DecidableEq ι] (L : PrimeList ι)
    (a : ∀ k, goodPrime (L.p k) (G.Q i)) (s : Finset ι)
    (f : (∀ k, Profile (D.site (L.p k) (a k)).K) → ℝ)

def extend (x : ∀ k : s, (D.site (L.p k) (a k)).draw j) (k : ι) :
    Profile (D.site (L.p k) (a k)).K :=
  if h : k ∈ s then (D.site (L.p k) (a k)).ideal j (x ⟨k,h⟩) else ⟨∅,∅⟩

lemma class_test (x y : ∀ k : s, (D.site (L.p k) (a k)).draw j)
    (h : ∀ k, (x k).e.toLinearMap.charpoly = (y k).e.toLinearMap.charpoly) :
    f (D.extend j L a s x) = f (D.extend j L a s y) := by
  apply congrArg f
  funext k
  unfold extend
  split_ifs with e
  · exact Form.same_profile (h ⟨k,e⟩)
  rfl

lemma restore (hr : Reads s f) (x : ∀ k, (D.site (L.p k) (a k)).draw j) :
    f (D.extend j L a s (Law.restrict s x)) =
      f fun k => (D.site _ (a k)).ideal j (x k) := by
  apply hr
  intro k hk
  simp [extend,hk,Law.restrict]

theorem on_type [Fintype ι] {C : ℝ} (h : D.Equidistributed C)
    (hr : Reads s f) (hb : ∀ x, |f x| ≤ 1) :
    |(Law.uniform (X.Param j)).E (fun t => f fun k => (D.site _ (a k)).realData j t) -
      (Law.family fun k => (D.site _ (a k)).dist j).E
        (fun y => f fun k => (D.site _ (a k)).ideal j (y k))| ≤
      C * exp (-(log (G.Q i))/2) * exp (∑ k ∈ s, C * L.cost k) := by
  have e := h j (L.sub s) (fun k => a k.val) (fun x => f (D.extend j L a s x))
    (fun _ => hb _) (D.class_test j L a s f)
  rw [L.price (by have := G.enough i; omega) s C] at e
  let P := fun k => (D.site _ (a k)).dist j
  let u := fun t k => (D.site _ (a k)).matrix j t
  change |(Law.uniform (X.Param j)).E (fun t => f (D.extend j L a s (Law.restrict s (u t)))) -
    (Law.family fun k : s => P k).E (fun x => f (D.extend j L a s x))| ≤ _ at e
  rw [Law.on_subset P s] at e
  simp_rw [D.restore j L a s f hr] at e
  exact e

theorem transfer {C : ℝ} (h : D.Equidistributed C) (H : Layout G) :
    (D.run H).OneVertex C := by
  intro ι _ _ P a s v f hr hb
  exact D.on_type (H.type v) P a s f h hr hb

end ProductBr.Family.Arithmetic
