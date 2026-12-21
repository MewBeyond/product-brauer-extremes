import ProductBr.Profile
import ProductBr.UnionLoss

noncomputable section
open Finset Polynomial
namespace ProductBr.Profile

open scoped Classical

variable {K : Type} [Field K] {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
  {f : Ω → Profile K} {g : Λ → Profile K} {P : Law Ω} {D : Law Λ}
  {q d : ℝ} {μ : K}

lemma Regular.frozen_high (h : Regular P f q d) {a : Profile K} (ha : a.small d) :
    P.pr (fun x => ∃ p ∈ a.hi, p ∈ (f x).hi) ≤ d*(2/q^2) :=
  P.union_bound (A:=fun p x => p ∈ (f x).hi) ha.2 (by positivity) (fun p _ => h.higher p)

lemma Regular.frozen (h : Regular P f q d) {a : Profile K} (ha : a.small d)
    (μ : K) (c : Label) :
    P.pr (fun x => hits μ c a (f x)) ≤ 4*d/q := by
  have hq := h.hq
  have hp : 0 < q := by linarith
  have hd := h.hd
  have h1 := P.union_bound (A:=fun t x => t ∈ (f x).lin) ha.1
    (c:=2/q) (by positivity) (fun t _ => h.upper t)
  refine (P.pr_mono (B:=fun x => (∃ t ∈ a.lin, t ∈ (f x).lin) ∨
    (∃ p ∈ a.hi, p ∈ (f x).hi)) ?_).trans ((P.union_two _ _).trans
      ((add_le_add h1 (h.frozen_high ha)).trans ?_))
  · rintro x (⟨t,ht,hu,_⟩|⟨_,e⟩)
    · exact Or.inl ⟨t,ht,hu⟩
    exact Or.inr e
  field_simp
  nlinarith

lemma Regular.duplicate (h : Regular P f q d) {a : Profile K} (ha : a.small d) :
    (∑ t ∈ a.lin, ∑ u ∈ a.lin, P.pr (fun x =>
      t ≠ u ∧ t ∈ (f x).lin ∧ u ∈ (f x).lin)) ≤ d*(d*(4/q^2)) := by
  have hd : 0 ≤ d := le_trans zero_le_one h.hd
  refine sum_budget ha.1 (by positivity) fun t _ => sum_budget ha.1 (by positivity) fun u _ => ?_
  by_cases he : t = u
  · subst u; simp [Law.pr]; positivity
  exact (P.pr_mono (fun _ hx => hx.2)).trans (h.joint _ _ he)

lemma Regular.both (h : Regular P f q d) {a : Profile K} (ha : a.small d)
    {b c : Bool} (hne : b ≠ c) (μ : K) :
    P.pr (fun x => hits μ (some b) a (f x) ∧ hits μ (some c) a (f x)) ≤ d*(d*(4/q^2)) := by
  let H := fun t u x => t ≠ u ∧ t ∈ (f x).lin ∧ u ∈ (f x).lin
  refine (P.pr_mono (B:=fun x => ∃ t ∈ a.lin, ∃ u ∈ a.lin, H t u x) ?_).trans
    ((P.union _ (fun t x => ∃ u ∈ a.lin, H t u x)).trans
      ((sum_le_sum (fun t _ => P.union _ (H t))).trans (h.duplicate ha)))
  intro x hx
  obtain ⟨t,ht,hf,hb⟩ := hx.1.resolve_right (fun hh => by cases hh.1)
  obtain ⟨u,hu,hg,hc⟩ := hx.2.resolve_right (fun hh => by cases hh.1)
  refine ⟨t,ht,u,hu,?_,hf,hg⟩
  rintro rfl
  exact different hne t ⟨hb,hc⟩

def score [Fintype K] (μ : K) (c : Label) (a b : Profile K) : ℝ :=
  ∑ t, bit (t ∈ a.lin ∧ t ∈ b.lin ∧ accepts c μ t)

lemma score_eq [Fintype K] (μ : K) (c : Label) (a b : Profile K) :
    score μ c a b = ∑ t ∈ a.lin, bit (t ∈ b.lin ∧ accepts c μ t) := by
  unfold score
  symm
  rw [← sum_subset (s₁:=a.lin) (s₂:=univ) (subset_univ _) (by
    intro t _ ht; simp [ht] : ∀ t ∈ (univ : Finset K), t ∉ a.lin →
      bit (t ∈ a.lin ∧ t ∈ b.lin ∧ accepts c μ t) = 0)]
  exact sum_congr rfl fun _ ht => by simp [ht]

lemma Regular.frozen_score [Fintype K] (h : Regular P f q d) {a : Profile K}
    (ha : a.small d) (μ : K) (c : Label) :
    |P.pr (fun x => hits μ c a (f x)) - P.E (fun x => score μ c a (f x))| ≤
      4*d^2/q^2 := by
  let H := fun t x => t ∈ (f x).lin ∧ accepts c μ t
  have he : P.E (fun x => score μ c a (f x)) = ∑ t ∈ a.lin, P.pr (H t) := by
    simp_rw [score_eq]
    exact P.sum _ (fun t x => bit (H t x))
  rw [he,abs_le]
  have h1 : P.pr (fun x => primary μ c a (f x)) ≤ P.pr (fun x => hits μ c a (f x)) :=
    P.pr_mono fun _ hx => Or.inl hx
  have h2 : P.pr (fun x => hits μ c a (f x)) ≤ (∑ t ∈ a.lin, P.pr (H t)) + d*(2/q^2) :=
    (P.union_two (fun x => primary μ c a (f x))
      (fun x => c = none ∧ ∃ p ∈ a.hi, p ∈ (f x).hi)).trans
      (add_le_add (P.union _ H) ((P.pr_mono (fun _ hx => hx.2)).trans (h.frozen_high ha)))
  have h3 : (∑ t ∈ a.lin, P.pr (H t)) - P.pr (fun x => primary μ c a (f x)) ≤
      d*(d*(4/q^2)) := by
    refine (P.inclusion_loss _ H).trans ((sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      P.pr_mono ?_).trans (h.duplicate ha))
    exact fun _ hh => ⟨hh.1,hh.2.1.1,hh.2.2.1⟩
  have heq : d*(d*(4/q^2)) = 4*d^2/q^2 := by ring
  have h4 : d*(2/q^2) ≤ 4*d^2/q^2 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [h.hd]) (sq_nonneg _)
  constructor <;> linarith

end ProductBr.Profile
