import ProductBr.SimpleWitness
import ProductBr.SplitRoot
import ProductBr.JointHit
import Mathlib.Algebra.Polynomial.SpecificDegree

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ : K}

def quadratic (μ t : K) : K[X] := C 1 * X^2 + C (-t) * X + C μ

lemma evaluate_quadratic (t : K) (F : Sim J μ) (x : V) :
    aeval F.e.toLinearMap (quadratic μ t) x =
      F.e (F.e x) - t • F.e x + μ • x := by
  simp only [quadratic,map_add,map_mul,aeval_X,aeval_C,map_one,one_mul,sq,
    LinearMap.add_apply,Module.End.mul_apply]
  change F.e (F.e x) + (-t) • F.e x + μ • x = _
  rw [neg_smul,sub_eq_add_neg]

lemma nonsplit (t : K) (h : ¬∃ a : K, a^2-t*a+μ=0) :
    Irreducible (quadratic μ t) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [quadratic,natDegree_quadratic one_ne_zero]; simp
  intro a ha
  exact h ⟨a,by simpa [quadratic,IsRoot,sub_eq_add_neg] using ha⟩

lemma adj_relation (μ t : K) :
    let p := quadratic μ t
    (AdjoinRoot.root p)^2-algebraMap K (AdjoinRoot p) t * AdjoinRoot.root p +
    algebraMap K (AdjoinRoot p) μ = 0 := by
  intro p
  have he : aeval (AdjoinRoot.root p) (quadratic μ t) = 0 := by
    rw [AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_self
  simpa only [quadratic,map_add,map_mul,map_pow,aeval_X,aeval_C,map_one,one_mul,
    map_neg,neg_mul,sub_eq_add_neg] using he

/-- A regular or repeated linear trace selects one fixed simple module in
advance, uniformly for every matrix of the given multiplier. -/
theorem representative [Fintype K] [Fintype V] (J : Form K V) (hμ : μ ≠ 0) (t : K) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Fintype L) (a : L),
      a ≠ 0 ∧ Generated K a ∧ rootTrace μ a = algebraMap K L t ∧
      ∀ F : Sim J μ, linearHit F t ↔ Root F a := by
  by_cases h : ∃ a : K, a^2-t*a+μ=0
  · obtain ⟨a,ha⟩ := h
    obtain ⟨hn,ht⟩ := root_trace_eq hμ ha
    exact ⟨K,inferInstance,inferInstance,inferInstance,a,hn,scalar_generated a,ht,fun F =>
      ⟨scalar_root F hμ ha,fun hr => root_linear hr hn ht⟩⟩
  let p := quadratic μ t
  have hp := nonsplit t h
  letI : Fact (Irreducible p) := ⟨hp⟩
  let a := AdjoinRoot.root p
  have hm : algebraMap K (AdjoinRoot p) μ ≠ 0 := (_root_.map_ne_zero (algebraMap K _)).mpr hμ
  obtain ⟨hn,ht⟩ := root_trace_eq hm (adj_relation μ t)
  refine ⟨AdjoinRoot p,inferInstance,inferInstance,adj_enum _ hp.ne_zero,a,hn,
    AdjoinRoot.adjoinRoot_eq_top,ht,fun F => ⟨?_,fun hr => root_linear hr hn ht⟩⟩
  rintro ⟨x,hx,he⟩
  rw [linear_recurrence] at he
  apply simple_witness F p hx
  rw [evaluate_quadratic,he]
  abel

variable [Fintype V] [Fintype K] [Nonempty (Sim J μ)] [NeZero (2:K)]

theorem single_target (witt : Witt J) (hμ : μ ≠ 0) (t : K) :
    (Law.uniform (Sim J μ)).pr (fun F => linearHit F t) ≤
      1 / ((Fintype.card K:ℝ)-1) := by
  obtain ⟨L,_,_,_,a,ha,ga,_,he⟩ := representative J hμ t
  rw [Law.pr_cong _ he]
  exact root_upper witt ha ga

theorem two_targets (witt : Witt J) (hμ : μ ≠ 0) {t u : K} (hne : t ≠ u) :
    (Law.uniform (Sim J μ)).pr (fun F => linearHit F t ∧ linearHit F u) ≤
      1 / ((Fintype.card K:ℝ)-1)^2 := by
  obtain ⟨L,_,_,_,a,ha,ga,ht,he⟩ := representative J hμ t
  obtain ⟨M,_,_,_,b,hb,gb,hu,hf⟩ := representative J hμ u
  rw [Law.pr_cong _ (fun F => and_congr (he F) (hf F))]
  exact two_roots witt ha hb ga gb ht hu hne

end ProductBr.Form
