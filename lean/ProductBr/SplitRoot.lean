import ProductBr.TraceOperator

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ a b t : K}

lemma complement_eigen [Fintype V] (F : Sim J μ) (hab : a*b = μ)
    (hμ : μ ≠ 0) {v : V} (hv : v ≠ 0) (he : F.e v = b • v) :
    ∃ x : V, x ≠ 0 ∧ F.e x = a • x := by
  by_contra! h
  let g : V →ₗ[K] V := F.e.toLinearMap - a • LinearMap.id
  have hi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx; by_contra hn; exact h x hn (sub_eq_zero.mp hx)
  apply hv
  apply J.perfect
  intro y
  obtain ⟨x,rfl⟩ := Finite.injective_iff_surjective.mp hi y
  have hb : b ≠ 0 := by intro h0; rw [h0,mul_zero] at hab; exact hμ hab.symm
  change J.B v (F.e x - a • x) = 0
  have eq := F.sim v x
  rw [he,J.smul] at eq
  rw [J.subR,J.smulR]
  apply mul_left_cancel₀ hb
  rw [mul_sub,eq,← hab]
  ring

lemma selected_eigen [Fintype V] (F : Sim J μ) (hμ : μ ≠ 0)
    (ha : a^2-t*a+μ=0) (hit : linearHit F t) : ∃ x : V, x ≠ 0 ∧ F.e x = a • x := by
  obtain ⟨v,hv,he⟩ := hit
  rw [linear_recurrence] at he
  have hm : a*(t-a)=μ := by linear_combination -ha
  by_cases hx : F.e v = (t-a) • v
  · exact complement_eigen F hm hμ hv hx
  refine ⟨F.e v - (t-a) • v,sub_ne_zero.mpr hx,?_⟩
  rw [map_sub,map_smul,he,smul_sub,smul_smul,hm,sub_smul]
  abel

lemma scalar_root [Fintype V] (F : Sim J μ) (hμ : μ ≠ 0)
    (ha : a^2-t*a+μ=0) (hit : linearHit F t) : Root F a := by
  obtain ⟨x,hx,he⟩ := selected_eigen F hμ ha hit
  refine ⟨LinearMap.toSpanSingleton K V x, smul_left_injective K hx,?_⟩
  intro c
  change F.e (c • x) = (a*c) • x
  rw [map_smul,he,smul_smul,mul_comm]

lemma root_trace_eq (hμ : μ ≠ 0) (h : a^2-t*a+μ=0) :
    a ≠ 0 ∧ a+μ/a=t := by
  have ha : a ≠ 0 := by intro he; simp [he,hμ] at h
  refine ⟨ha,?_⟩
  field_simp
  linear_combination h

lemma scalar_generated (a : K) : Generated K a := by
  apply top_unique
  intro x _
  exact (Algebra.adjoin K ({a} : Set K)).algebraMap_mem x

end ProductBr.Form
