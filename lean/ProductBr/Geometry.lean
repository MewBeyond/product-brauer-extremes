import ProductBr.StudyWord
import ProductBr.LawMap
import ProductBr.Kubilius

noncomputable section
open Finset Real
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F)
variable {ι : Type} (L : PrimeList ι) (a : ∀ i, goodPrime (L.p i) S.Q)

abbrev board (i : ι) := S.V → Profile (S.site (L.p i) (a i)).K
abbrev player (i : ι) := ∀ v, (S.site (L.p i) (a i)).draw v

def bench (i : ι) : Law (S.player L a i) := Law.family (S.site (L.p i) (a i)).dist

def actual (i : ι) (x : S.sample) : S.board L a i :=
  fun v => (S.site (L.p i) (a i)).realData v (x v)

def ideal (i : ι) (y : S.player L a i) : S.board L a i :=
  fun v => (S.site (L.p i) (a i)).ideal v (y v)

/-- Normalization of the level-one error. -/
def remainder (C : ℝ) := C * exp (-(log S.Q)/2)

/-- Geometric comparison at squarefree levels. Tests see only the
unaveraged factor sets on the chosen primes and vertices. -/
def Level (h : ℕ) (C : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (M : PrimeList J)
    (b : ∀ i, goodPrime (M.p i) S.Q) (s : Finset J) (t : Finset S.V), t.card ≤ h →
    ∀ f : (∀ i, S.board M b i) → ℝ,
    (∀ x y, (∀ i ∈ s, ∀ v ∈ t, x i v = y i v) → f x = f y) →
    (∀ x, |f x| ≤ 1) →
    |S.P.E (fun x => f (fun i => S.actual M b i x)) -
      (Law.family (S.bench M b)).E (fun y => f (fun i => S.ideal M b i (y i)))| ≤
      S.remainder C * exp (∑ i ∈ s, C * M.cost i)

variable [Fintype ι] [DecidableEq ι] {h : ℕ} {C : ℝ} {Alphabet : Type} [Fintype Alphabet]

def data (f : ∀ i, S.board L a i → Alphabet) : Law (ι → Alphabet) :=
  S.P.map fun x i => f i (S.actual L a i x)

def model (f : ∀ i, S.board L a i → Alphabet) (i : ι) : Law Alphabet :=
  (S.bench L a i).map fun x => f i (S.ideal L a i x)

theorem transfer (geo : S.Level h C) (t : Finset S.V) (ht : t.card ≤ h)
    (f : ∀ i, S.board L a i → Alphabet)
    (hf : ∀ i x y, (∀ v ∈ t, x v = y v) → f i x = f i y) :
    Levels (S.data L a f) (Law.family (S.model L a f)) (fun i => C * L.cost i)
      (S.remainder C) := by
  intro s g hg hb
  unfold data model
  rw [Law.map_E,Law.push_eval (S.bench L a) (fun i y => f i (S.ideal L a i y))]
  exact geo L a s t ht (fun x => g (fun i => f i (x i)))
    (fun x y he => hg _ _ (fun i hi => hf i _ _ (he i hi)))
    (fun _ => hb _)

end ProductBr.Study
