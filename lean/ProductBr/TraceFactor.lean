import ProductBr.TraceRoot

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ : K}
  [Fintype V] [Fintype K] [Nonempty (Sim J μ)] [NeZero (2:K)]

/-- A real-trace irreducible in the monic reciprocal presentation. -/
def factorHit (F : J.Sim μ) (h : K[X]) : Prop :=
  ∃ f : K[X], F.e.toLinearMap.charpoly = lift μ f ∧ h ∣ f

omit [Fintype K] [Nonempty (Sim J μ)] [NeZero (2:K)] in
lemma lift_event (F : J.Sim μ) {p h : K[X]} [Fact (Irreducible p)]
    (ha : AdjoinRoot.root p ≠ 0) (hz : aeval (rootTrace μ (AdjoinRoot.root p)) h = 0)
    (hf : factorHit F h) : Root F (AdjoinRoot.root p) := by
  obtain ⟨f,he,g,hg⟩ := hf
  apply char_root
  rw [he]
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq,lift_eval μ f ha,hg,map_mul,hz,zero_mul,mul_zero]

theorem real_factor (hu : μ ≠ 0) (h : K[X]) (hm : h.Monic) (hh : Irreducible h) :
    (Law.uniform (J.Sim μ)).pr (fun F => factorHit F h) ≤
      1 / ((Fintype.card K:ℝ)^h.natDegree - 1) := by
  obtain ⟨p,hp,hd⟩ := lift_factor hm hh μ
  letI : Fact (Irreducible p) := ⟨hp⟩
  letI := adj_enum p hp.ne_zero
  obtain ⟨ha,hz⟩ := lifted_root hm hu hd
  have hq : 1 < (Fintype.card K:ℝ) := by
    exact_mod_cast (Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial K))
  have hpos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hh)
  have hd' := trace_rank hh hz
  have hb := degree_hit J.extend ha AdjoinRoot.adjoinRoot_eq_top (μ:=μ)
  rw [le_div_iff₀' (sub_pos.mpr (one_lt_pow₀ hq hpos.ne'))]
  refine le_trans ?_ hb
  exact mul_le_mul (sub_le_sub (pow_le_pow_right₀ hq.le hd') le_rfl)
    (Law.pr_mono _ (fun F => lift_event F ha hz)) (Law.pr_nn _ _)
    (sub_nonneg.mpr (one_le_pow₀ hq.le))

end ProductBr.Form
