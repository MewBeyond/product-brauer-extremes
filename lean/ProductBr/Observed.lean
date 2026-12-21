import ProductBr.Trial

noncomputable section
open Finset Real ProductBr.Window
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F)
variable {C : ℝ} {u h : ℕ}
variable {κ : Type} [Fintype κ] {rho : ℝ} (B : Columns κ S.E rho)

def observed (C : ℝ) (u : ℕ) (x : S.sample) (i : S.rows C u) :=
  S.letter (S.sieveList C u) (S.usable C u) B i
    (S.actual (S.sieveList C u) (S.usable C u) i x)

def reference (C : ℝ) (u : ℕ) : S.rows C u → Law (Finset κ) :=
  S.model (S.sieveList C u) (S.usable C u)
    (S.letter (S.sieveList C u) (S.usable C u) B)

theorem observed_sum (x : S.sample) (j : κ) :
    (∑ i, bit (j ∈ S.observed B C u x i)) =
      S.subtotal C u (B.kind j) (B.edge j) x := by
  exact sum_congr rfl fun _ _ => congrArg bit (propext (S.letter_actual _ _ B _ x j))

theorem reference_pattern (hr : 1/2 ≤ rho ∧ rho ≤ 1) (i : S.rows C u) :
    Pattern (S.reference B C u i) ((S.sieveList C u).norm i)
      (rho / (S.sieveList C u).norm i) (20*(d:ℝ)^2) :=
  S.letter_pattern _ _ B hr i

theorem word_variation (hw : Valid S.Q F C u) (geo : S.Level h C)
    (hn : 2 * Fintype.card κ ≤ h) (hk : 4*Fintype.card κ*(d:ℝ) ≤ C) :
    Variation (S.P.map (S.observed B C u))
      (Law.family (S.reference B C u)) (price S.Q C u) := by
  exact hw.sieve ∅ _ _ (S.letter_levels _ (S.usable C u) B geo hn)
    (fun i => (S.letter_rate _ (S.usable C u) B i).trans
      (div_le_div_of_nonneg_right hk ((S.sieveList C u).pos i).le))

variable (c : Label) (e : S.E) (v : S.V) (z : S.Ω v)

def fixedSample (C : ℝ) (u : ℕ) (x : S.sample) (i : S.rows C u) :=
  S.frozen (S.sieveList C u) (S.usable C u) c e v z i
    (S.actual (S.sieveList C u) (S.usable C u) i x)

def coin (C : ℝ) (u : ℕ) : S.rows C u → Law Bool :=
  S.model (S.sieveList C u) (S.usable C u)
    (S.frozen (S.sieveList C u) (S.usable C u) c e v z)

theorem fixed_sum (x : S.sample) :
    (∑ i, bit (S.fixedSample c e v z C u x i = true)) =
      S.subtotal C u c e (Function.update x v z) := by
  exact sum_congr rfl fun _ _ => congrArg bit (propext (S.frozen_actual _ _ c e v z _ x))

theorem coin_rate (hv : v ∈ S.graph.ends e) (i : S.rows C u) :
    (S.coin c e v z C u i).pr (· = true) ≤ 4*d/(S.sieveList C u).norm i :=
  S.given_bound _ (S.usable C u) c e v z hv i

theorem fixed_variation (hv : v ∈ S.graph.ends e) (hw : Valid S.Q F C u)
    (geo : S.Level h C) (hn : 2 ≤ h) (hk : 4*(d:ℝ) ≤ C) :
    Variation (S.P.map (S.fixedSample c e v z C u))
      (Law.family (S.coin c e v z C u)) (price S.Q C u) := by
  refine hw.sieve false _ _ (S.frozen_levels _ (S.usable C u) c e v z geo hn) ?_
  intro i
  refine (Law.pr_mono _ ?_).trans ((S.coin_rate c e v z hv i).trans
    (div_le_div_of_nonneg_right hk ((S.sieveList C u).pos i).le))
  intro b; cases b <;> simp

end ProductBr.Study
