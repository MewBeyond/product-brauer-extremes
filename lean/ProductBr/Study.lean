import ProductBr.Site
import ProductBr.Columns
import ProductBr.Omission

noncomputable section
open Finset
namespace ProductBr

open scoped Classical

/-- One finite experiment. Field size and the entire deterministic graph
can change between experiments. Only d and F are uniform cutoffs. -/
structure Study (d F : ℕ) where
  Q : ℕ
  hQ : 2 ≤ Q
  large : ∀ p, Nat.Prime p → F < p → goodPrime p Q
  hd : 1 ≤ d
  V : Type
  [finiteV : Fintype V]
  [decV : DecidableEq V]
  E : Type
  [finiteE : Fintype E]
  [decE : DecidableEq E]
  graph : Pairing V E
  Ω : V → Type
  [finiteΩ : ∀ v, Fintype (Ω v)]
  [inhΩ : ∀ v, Nonempty (Ω v)]
  U : ∀ v, Law (Ω v)
  g : V → ℕ
  positive (v : V) : 0 < g v
  bounded (v : V) : 2 * g v ≤ d
  A : Type
  [ringA : CommRing A]
  σ : A →+* ℂ
  faithful : Function.Injective σ
  roots : ∀ v, Ω v → Fin (g v) → A
  weil : ∀ v x, Surface.Weil σ Q (roots v x)
  order : ∀ e, Ω (graph.l e) → Ω (graph.r e) → ℕ
  formula : ∀ e x y, Surface.ArtinTate (weil (graph.l e) x) (weil (graph.r e) y) (order e x y)
  site : ∀ p, goodPrime p Q → Site roots Q p

attribute [instance] Study.finiteV Study.decV Study.finiteE Study.decE
  Study.finiteΩ Study.inhΩ Study.ringA

namespace Study

variable {d F : ℕ} (S : Study d F)

abbrev sample := ∀ v, S.Ω v

def P : Law S.sample := Law.family S.U

def B (e : S.E) (x : S.sample) := S.order e (x (S.graph.l e)) (x (S.graph.r e))

def res (e : S.E) (x : S.sample) : S.A :=
  Surface.cross (S.roots (S.graph.l e) (x (S.graph.l e)))
    (S.roots (S.graph.r e) (x (S.graph.r e)))

def localHit (p : ℕ) (h : goodPrime p S.Q) (c : Label) (e : S.E) (x : S.sample) : Prop :=
  S.graph.event (S.site p h).realData S.Q c e x

def factors (c : Label) (e : S.E) (x : S.sample) : Finset ℕ :=
  match c with
  | none => (S.B e x).primeFactors
  | some b => (S.B e x).primeFactors.filter fun p =>
      S.res e x ≠ 0 ∧ ∃ h : goodPrime p S.Q, S.localHit p h (some b) e x

def W (c : Label) (e : S.E) (x : S.sample) : ℝ := (S.factors c e x).card

lemma W_total (e : S.E) (x : S.sample) :
    S.W none e x = ((S.B e x).primeFactors.card:ℝ) := rfl

lemma W_nonnegative (c : Label) (e : S.E) (x : S.sample) : 0 ≤ S.W c e x :=
  Nat.cast_nonneg _

lemma W_reads (c : Label) (e : S.E) : Reads (S.graph.ends e) (S.W c e) := by
  intro x y h
  have hl := h (S.graph.l e) (by simp)
  have hr := h (S.graph.r e) (by simp)
  cases c <;> simp only [W,factors,B,res,localHit,Pairing.event,hl,hr]

theorem exceptional_marks (b : Bool) (e : S.E) (x : S.sample) (h : S.res e x = 0) :
    S.W (some b) e x = 0 := by simp [W,factors,h]

lemma size_order (e : S.E) (x : S.sample) (hn : S.res e x ≠ 0) :
    0 < S.B e x ∧ S.B e x ≤ S.Q ^ (5*(d*d)) := by
  have he := Surface.order_bound _ _ S.hQ S.faithful (S.formula e (x _) (x _)) hn
  rw [Fintype.card_fin,Fintype.card_fin] at he
  have h : ∀ v, S.g v ≤ d := fun v => by have := S.bounded v; omega
  exact ⟨he.1,he.2.trans (Nat.pow_le_pow_right (by have := S.hQ; omega)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (h _) (h _))))⟩

end Study

end ProductBr
