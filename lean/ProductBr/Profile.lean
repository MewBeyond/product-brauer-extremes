import ProductBr.CommonFactor
import ProductBr.PlaneLower
import ProductBr.TraceMarks

noncomputable section
open Finset Polynomial
namespace ProductBr

open scoped Classical

abbrev Label := Option Bool

def density : Label → ℝ
  | none => 1
  | some _ => 1/2

lemma density_range (c : Label) : 1/2 ≤ density c ∧ density c ≤ 1 := by
  cases c <;> norm_num [density]

structure Profile (K : Type) [Field K] where
  lin : Finset K
  hi : Finset K[X]

namespace Profile

variable {K : Type} [Field K] {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
  {f : Ω → Profile K} {g : Λ → Profile K} {P : Law Ω} {D : Law Λ}
  {q d : ℝ} {μ : K}

def small (a : Profile K) (d : ℝ) : Prop := a.lin.card ≤ d ∧ a.hi.card ≤ d

def accepts (c : Label) (μ t : K) : Prop :=
  match c with
  | none => True
  | some b => Quadratic.mark b μ t

def primary (μ : K) (c : Label) (a b : Profile K) : Prop :=
  ∃ t ∈ a.lin, t ∈ b.lin ∧ accepts c μ t

def hits (μ : K) (c : Label) (a b : Profile K) : Prop :=
  primary μ c a b ∨ c = none ∧ ∃ p ∈ a.hi, p ∈ b.hi

theorem hits_symm (μ : K) (c : Label) (a b : Profile K) :
    hits μ c a b ↔ hits μ c b a := by
  unfold hits primary
  constructor <;> rintro (⟨t,ht,ht',he⟩|⟨h,p,hp,hp'⟩)
  · exact Or.inl ⟨_,ht',ht,he⟩
  · exact Or.inr ⟨h,p,hp',hp⟩
  · exact Or.inl ⟨_,ht',ht,he⟩
  · exact Or.inr ⟨h,p,hp',hp⟩

lemma hits_total (c : Label) (a b : Profile K) (h : hits μ c a b) :
    hits μ none a b := by
  rcases h with ⟨t,ht,ht',_⟩|⟨_,hh⟩
  · exact Or.inl ⟨_,ht,ht',trivial⟩
  exact Or.inr ⟨rfl,hh⟩

lemma different {b c : Bool} (h : b ≠ c) (t : K) :
    ¬ (Quadratic.mark b μ t ∧ Quadratic.mark c μ t) := by
  cases b <;> cases c <;> simp_all [Quadratic.mark]

lemma accepted [Fintype K] [NeZero (2:K)] (hμ : μ ≠ 0) (c : Label) :
    |(∑ t, bit (accepts c μ t)) - density c * Fintype.card K| ≤ 2 := by
  cases c with
  | none => simp [accepts,density]
  | some b => simpa [accepts,density,div_eq_mul_inv,mul_comm] using Quadratic.balance hμ b

structure Regular (P : Law Ω) (f : Ω → Profile K) (q d : ℝ) : Prop where
  hq : 3 ≤ q
  hd : 1 ≤ d
  size (x : Ω) : (f x).small d
  upper (t : K) : P.pr (fun x => t ∈ (f x).lin) ≤ 2/q
  main (t : K) : |P.pr (fun x => t ∈ (f x).lin) - 1/q| ≤ 4/q^2
  joint (t u : K) : t ≠ u → P.pr (fun x => t ∈ (f x).lin ∧ u ∈ (f x).lin) ≤ 4/q^2
  higher (p : K[X]) : P.pr (fun x => p ∈ (f x).hi) ≤ 2/q^2

end Profile

namespace Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ : K} [Fintype V] [Fintype K]

def profile (F : Sim J μ) : Profile K := ⟨linearSet F,highSet F⟩

theorem hits_total (F : Sim J μ) {W : Type} [AddCommGroup W] [Module K W] [Fintype W]
    {J' : Form K W} (G : Sim J' μ) (hμ : μ ≠ 0) :
    Profile.hits μ none (profile F) (profile G) ↔
      ¬ IsCoprime F.e.toLinearMap.charpoly G.e.toLinearMap.charpoly := by
  rw [common_iff F G hμ]
  simp [Profile.hits,Profile.primary,Profile.accepts,profile]

end Form

end ProductBr
