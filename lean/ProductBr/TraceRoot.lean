import ProductBr.TraceLift

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

variable {K L : Type} [Field K] [Field L] [Algebra K L] {μ : K} {h : K[X]} {a : L}

theorem trace_rank [Fintype L] (hh : Irreducible h) (hz : aeval (rootTrace μ a) h = 0) :
    h.natDegree ≤ traceDegree μ a := by
  letI : Fact (Irreducible h) := ⟨hh⟩
  let B := Algebra.adjoin K ({rootTrace μ a} : Set L)
  let t : B := ⟨rootTrace μ a,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have ht : aeval t h = 0 := by
    apply (show Function.Injective B.val from Subtype.val_injective)
    rw [← aeval_algHom_apply,map_zero]
    exact hz
  let e := AdjoinRoot.liftHom h t ht
  letI : Module.Finite K B := Module.Finite.of_finite
  have hi := LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
  rw [(AdjoinRoot.powerBasis hh.ne_zero).finrank,AdjoinRoot.powerBasis_dim] at hi
  exact hi

lemma lift_factor (hm : h.Monic) (hh : Irreducible h) (μ : K) :
    ∃ p : K[X], Irreducible p ∧ p ∣ lift μ h := by
  have hn : ¬ IsUnit (lift μ h) := by
    intro hu
    have h1 := lift_top μ hm
    have h2 := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hh)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_eq_zero_of_isUnit hu]; omega)] at h1
    exact zero_ne_one h1
  obtain ⟨p,_,hp,hd⟩ := exists_monic_irreducible_factor _ hn
  exact ⟨p,hp,hd⟩

lemma lifted_root (hm : h.Monic) (hu : μ ≠ 0) {p : K[X]} [Fact (Irreducible p)]
    (hd : p ∣ lift μ h) :
    AdjoinRoot.root p ≠ 0 ∧ aeval (rootTrace μ (AdjoinRoot.root p)) h = 0 := by
  have ha : AdjoinRoot.root p ≠ 0 := by
    intro e
    have hx : X ∣ p := by
      have hd' : p ∣ X := AdjoinRoot.mk_eq_zero.mp (AdjoinRoot.mk_X.trans e)
      exact ((Irreducible.dvd_irreducible_iff_associated (show Irreducible p from Fact.out) irreducible_X).mp hd').symm.dvd
    have h0 := (dvd_iff_isRoot.mp (show X - C 0 ∣ lift μ h by simpa using hx.trans hd))
    exact pow_ne_zero _ hu ((lift_zero μ hm).symm.trans (IsRoot.def.mp h0))
  refine ⟨ha,?_⟩
  have he := (AdjoinRoot.aeval_eq (lift μ h)).trans (AdjoinRoot.mk_eq_zero.mpr hd)
  rw [lift_eval μ h ha] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha)

end ProductBr.Form
