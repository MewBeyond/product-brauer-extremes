import ProductBr.Replace

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Study

/-- The only Frobenius estimate needed for a single vertex. The test
depends on the unaveraged factor sets at the indicated squarefree level. -/
def OneVertex {d F : ℕ} (S : Study d F) (C : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (L : PrimeList J)
    (a : ∀ i, goodPrime (L.p i) S.Q) (s : Finset J) (v : S.V)
    (f : (∀ i, Profile (S.site (L.p i) (a i)).K) → ℝ),
    Reads s f → (∀ x, |f x| ≤ 1) →
    |(S.U v).E (fun x => f (fun i => (S.site (L.p i) (a i)).realData v x)) -
      (Law.family fun i => (S.site (L.p i) (a i)).dist v).E
      (fun y => f (fun i => (S.site (L.p i) (a i)).ideal v (y i)))| ≤
      S.remainder C * exp (∑ i ∈ s, C * L.cost i)

variable {d F : ℕ} (S : Study d F) {C : ℝ} {J : Type} [Fintype J] [DecidableEq J]
  (L : PrimeList J) (a : ∀ i, goodPrime (L.p i) S.Q)

abbrev rowDraw (v : S.V) := ∀ i, (S.site (L.p i) (a i)).draw v

def rowLaw (v : S.V) : Law (S.rowDraw L a v) :=
  Law.family fun i => (S.site (L.p i) (a i)).dist v

def hybrid (s : Finset S.V) (x : S.sample) (y : ∀ v, S.rowDraw L a v)
    (i : J) (v : S.V) : Profile (S.site (L.p i) (a i)).K :=
  if v ∈ s then (S.site (L.p i) (a i)).ideal v (y v i)
  else (S.site (L.p i) (a i)).realData v (x v)

variable {s : Finset J} (f : (∀ i, S.board L a i) → ℝ)

def switchTest (r : Finset S.V) (x : S.sample) (y : ∀ v, S.rowDraw L a v)
    (v : S.V) (z : ∀ i, Profile (S.site (L.p i) (a i)).K) :=
  f fun i => Function.update (S.hybrid L a r x y i) v (z i)

omit [Fintype J] [DecidableEq J] in
lemma switch_left (r : Finset S.V) (x : S.sample) (y : ∀ v, S.rowDraw L a v)
    (v : S.V) (hv : v ∉ r) (u : S.Ω v) :
    f (S.hybrid L a r (Function.update x v u) y) =
      S.switchTest L a f r x y v (fun i => (S.site _ (a i)).realData v u) := by
  refine congrArg f (funext fun i => funext fun b => ?_)
  by_cases e : b=v
  · subst b; simp [hybrid,hv]
  simp [hybrid,e]

omit [Fintype J] [DecidableEq J] in
lemma switch_right (r : Finset S.V) (x : S.sample) (y : ∀ v, S.rowDraw L a v)
    (v : S.V) (u : S.rowDraw L a v) :
    f (S.hybrid L a (insert v r) x (Function.update y v u)) =
      S.switchTest L a f r x y v (fun i => (S.site _ (a i)).ideal v (u i)) := by
  refine congrArg f (funext fun i => funext fun b => ?_)
  by_cases e : b=v
  · subst b; simp [hybrid]
  simp [hybrid,e]

end ProductBr.Study
