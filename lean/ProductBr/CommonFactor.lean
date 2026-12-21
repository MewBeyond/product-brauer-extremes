import ProductBr.Factors
import ProductBr.LinearTarget

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

open scoped Classical

variable {K : Type} [Field K] {μ : K}

lemma small_trace {L : Type} [Field L] [Algebra K L] [Fintype L] {a : L}
    (hdeg : ¬ 2 ≤ traceDegree μ a) :
    ∃ t : K, rootTrace μ a = algebraMap K L t := by
  let A := Algebra.adjoin K ({rootTrace μ a} : Set L)
  have hA : Module.finrank K A = 1 := by
    change ¬ 2 ≤ Module.finrank K A at hdeg
    have := Module.finrank_pos (R:=K) (M:=A)
    omega
  have h : rootTrace μ a ∈ A := Algebra.subset_adjoin (Set.mem_singleton _)
  rw [Subalgebra.finrank_eq_one_iff.mp hA, Algebra.mem_bot] at h
  exact ⟨h.choose,h.choose_spec.symm⟩

lemma factor_test (f g : K[X]) : ¬ IsCoprime f g ↔
    ∃ p : K[X], p.Monic ∧ Irreducible p ∧ p ∣ f ∧ p ∣ g := by
  rw [← gcd_isUnit_iff]
  constructor
  · intro h
    obtain ⟨p,hm,hi,hd⟩ := exists_monic_irreducible_factor _ h
    exact ⟨p,hm,hi,hd.trans (gcd_dvd_left _ _),hd.trans (gcd_dvd_right _ _)⟩
  rintro ⟨p,_,hi,hf,hg⟩ hu
  exact hi.not_isUnit (isUnit_of_dvd_unit (dvd_gcd hf hg) hu)

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype V] [Fintype W] {J : Form K V} {J' : Form K W}

omit [Fintype V] in
lemma root_ne {L : Type} [Field L] [Algebra K L] {a : L} {F : Sim J μ}
    (h : Root F a) : a ≠ 0 := by
  rintro rfl
  obtain ⟨w,hi,he⟩ := h
  have e := he 1
  rw [zero_mul,map_zero] at e
  exact one_ne_zero (hi ((F.e.map_eq_zero_iff.mp e).trans (map_zero _).symm))

lemma common_linear (F : Sim J μ) (G : Sim J' μ) (hμ : μ ≠ 0) (t : K)
    (hF : linearHit F t) (hG : linearHit G t) :
    ¬ IsCoprime F.e.toLinearMap.charpoly G.e.toLinearMap.charpoly := by
  rw [factor_test]
  by_cases h : ∃ a : K, a^2-t*a+μ=0
  · obtain ⟨a,ha⟩ := h
    have aux : ∀ {U : Type} [AddCommGroup U] [Module K U] [Fintype U] {B : Form K U}
        (H : Sim B μ), linearHit H t → X - C a ∣ H.e.toLinearMap.charpoly := by
      intro U _ _ _ B H hh
      rw [dvd_iff_isRoot, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      obtain ⟨x,hx,he⟩ := selected_eigen H hμ ha hh
      exact Module.End.hasEigenvalue_of_hasEigenvector
        (x:=x) ⟨Module.End.mem_eigenspace_iff.mpr he,hx⟩
    exact ⟨_,monic_X_sub_C a,irreducible_X_sub_C a,aux F hF,aux G hG⟩
  have hp := nonsplit t h
  letI : Fact (Irreducible (quadratic μ t)) := ⟨hp⟩
  have aux : ∀ {U : Type} [AddCommGroup U] [Module K U] [Fintype U] {B : Form K U}
      (H : Sim B μ), linearHit H t → quadratic μ t ∣ H.e.toLinearMap.charpoly := by
    intro U _ _ _ B H hh
    obtain ⟨x,hx,he⟩ := hh
    rw [linear_recurrence] at he
    apply (char_root_iff H _).mpr
    apply simple_witness H _ hx
    rw [evaluate_quadratic,he]
    abel
  exact (factor_test _ _).mp (fun hc => hp.not_isUnit
    (isUnit_of_dvd_unit (dvd_gcd (aux F hF) (aux G hG)) ((gcd_isUnit_iff _ _).mpr hc)))

theorem common_iff [Fintype K] (F : Sim J μ) (G : Sim J' μ) (hμ : μ ≠ 0) :
    ¬ IsCoprime F.e.toLinearMap.charpoly G.e.toLinearMap.charpoly ↔
      (∃ t ∈ linearSet F, t ∈ linearSet G) ∨
      (∃ p ∈ highSet F, p ∈ highSet G) := by
  constructor
  · intro h
    obtain ⟨p,hm,hi,hF,hG⟩ := (factor_test _ _).mp h
    letI : Fact (Irreducible p) := ⟨hi⟩
    letI := adj_enum _ hi.ne_zero
    have hf := char_root F p hF
    have ha := root_ne hf
    by_cases hd : 2 ≤ traceDegree μ (AdjoinRoot.root p)
    · have hh : high μ p := ⟨hi,ha,hd⟩
      exact Or.inr ⟨p,(in_high _ _).mpr ⟨⟨hi,hm,hF⟩,hh⟩,
        (in_high _ _).mpr ⟨⟨hi,hm,hG⟩,hh⟩⟩
    obtain ⟨t,ht⟩ := small_trace hd
    exact Or.inl ⟨t,(in_linear _ _).mpr (root_linear hf ha ht),
      (in_linear _ _).mpr (root_linear (char_root G p hG) ha ht)⟩
  rintro (⟨t,hF,hG⟩|⟨p,hF,hG⟩)
  · exact common_linear F G hμ t ((in_linear F t).mp hF) ((in_linear G t).mp hG)
  obtain ⟨hi,hm,hd⟩ := ((in_high F p).mp hF).1
  exact (factor_test _ _).mpr ⟨p,hm,hi,hd,((in_high G p).mp hG).1.2.2⟩

end ProductBr.Form
