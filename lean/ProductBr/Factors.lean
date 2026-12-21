import ProductBr.CharpolyRoot
import ProductBr.FrameHits
import ProductBr.TraceOperator

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ : K} [Fintype V] [Fintype K]

def high (μ : K) (p : K[X]) : Prop :=
  ∃ h : Irreducible p, letI : Fact (Irreducible p) := ⟨h⟩
                      AdjoinRoot.root p ≠ 0 ∧ 2 ≤ traceDegree μ (AdjoinRoot.root p)

def highSet (F : Sim J μ) : Finset K[X] :=
  (UniqueFactorizationMonoid.normalizedFactors F.e.toLinearMap.charpoly).toFinset.filter (high μ)

omit [Fintype K] in
lemma in_high (F : Sim J μ) (p : K[X]) :
    p ∈ highSet F ↔ (Irreducible p ∧ p.Monic ∧ p ∣ F.e.toLinearMap.charpoly) ∧ high μ p := by
  rw [highSet, mem_filter, Multiset.mem_toFinset,
    Polynomial.mem_normalizedFactors_iff F.e.toLinearMap.charpoly_monic.ne_zero]

omit [Fintype K] in
theorem high_card (F : Sim J μ) :
    (highSet F).card ≤ Module.finrank K V := by
  let s := highSet F
  have ht : ∀ p ∈ s, Irreducible p ∧ p.Monic ∧ p ∣ F.e.toLinearMap.charpoly :=
    fun p h => ((in_high F p).mp h).1
  have hd : (∏ p ∈ s, p) ∣ F.e.toLinearMap.charpoly := by
    apply prod_dvd_of_coprime _ (fun i hi => (ht _ hi).2.2)
    intro i hi j hj hne
    rcases (ht _ hi).1.isCoprime_or_dvd j with h | h
    · exact h
    exact (hne (eq_of_monic_of_associated (ht i hi).2.1 (ht j hj).2.1
      (((ht i hi).1.dvd_irreducible_iff_associated (ht j hj).1).mp h))).elim
  have h := natDegree_le_of_dvd hd F.e.toLinearMap.charpoly_monic.ne_zero
  rw [LinearMap.charpoly_natDegree, natDegree_prod _ _ (fun i hi => (ht _ hi).1.ne_zero)] at h
  refine le_trans ?_ h
  calc
    s.card = ∑ _i ∈ s, 1 := by simp
    _ ≤ _ := sum_le_sum fun i hi =>
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (ht i hi).1)

def linearSet (F : Sim J μ) : Finset K :=
  univ.filter (linearHit F)

omit [Fintype V] in
@[simp] lemma in_linear (F : Sim J μ) (t : K) :
    t ∈ linearSet F ↔ linearHit F t := by simp [linearSet]

theorem linear_card (F : Sim J μ) :
    (linearSet F).card ≤ Module.finrank K V := by
  let G : Module.End K V := F.e.toLinearMap + μ • F.e.symm.toLinearMap
  have hs : linearSet F ⊆ G.charpoly.roots.toFinset := by
    intro t ht
    obtain ⟨x,hx,he⟩ := (in_linear F t).mp ht
    rw [Multiset.mem_toFinset,mem_roots G.charpoly_monic.ne_zero,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x:=x) ⟨Module.End.mem_eigenspace_iff.mpr he,hx⟩
  exact (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (le_of_eq G.charpoly_natDegree)))

theorem high_target [Nonempty (Sim J μ)] [NeZero (2:K)] (witt : Witt J)
    (hq : 3 ≤ (Fintype.card K : ℝ)) (p : K[X]) :
    (Law.uniform (Sim J μ)).pr (fun F => p ∈ highSet F) ≤ 2 / (Fintype.card K : ℝ)^2 := by
  let q : ℝ := Fintype.card K
  have h3 : 3 ≤ q := hq
  by_cases hh : high μ p
  · obtain ⟨hp,ha,hdeg⟩ := hh
    letI : Fact (Irreducible p) := ⟨hp⟩
    letI := adj_enum p hp.ne_zero
    let a := AdjoinRoot.root p
    have h := degree_hit (μ:=μ) (a:=a) witt ha AdjoinRoot.adjoinRoot_eq_top
    obtain h' := pow_le_pow_right₀ (show 1 ≤ q by linarith) hdeg
    have hpos : 0 < q^2 - 1 := by nlinarith
    have hle : q^2 - 1 ≤ q ^ traceDegree μ a - 1 := by gcongr
    refine le_trans ((Law.uniform (Sim J μ)).pr_mono
      (B:=fun F => Root F a) (fun F hf => char_root F p ((in_high _ _).mp hf).1.2.2)) ?_
    refine le_trans ((le_div_iff₀' (hpos.trans_le hle)).mpr h) ?_
    rw [div_le_div_iff₀ (hpos.trans_le hle) (by positivity)]
    change 1 * q^2 ≤ 2 * (q ^ traceDegree μ a - 1)
    nlinarith
  · have h0 : (Law.uniform (Sim J μ)).pr (fun F => p ∈ highSet F) ≤ 0 := by
      apply Law.upper
      intro F
      exact (bit_no (fun h => hh ((in_high F p).mp h).2)).le
    exact h0.trans (by positivity)

end ProductBr.Form
