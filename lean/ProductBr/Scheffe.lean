import ProductBr.CubeMass

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Falling

variable {Z : Type}

lemma push_total {Ω : Type} [Fintype Ω] (P : Law Ω) (f : Ω → Z) :
    HasSum (fun z => P.pr (fun x => f x = z)) 1 := by
  classical
  have he := hasSum_sum (s:=univ) (fun x _ => hasSum_ite_eq (f x) (P.w x))
  rw [P.total] at he
  refine he.congr_fun fun z => sum_congr rfl fun x _ => ?_
  by_cases h : f x = z
  · simp [h]
  simp [h,Ne.symm h]

theorem scheffe {α : Type} {l : Filter α} {p : α → Z → ℝ} {q : Z → ℝ}
    (hp : ∀ i z, 0 ≤ p i z) (hq : ∀ z, 0 ≤ q z)
    (hp1 : ∀ i, HasSum (p i) 1) (hq1 : HasSum q 1)
    (h : ∀ z, Tendsto (fun i => p i z) l (𝓝 (q z))) :
    Tendsto (fun i => ∑' z, |p i z-q z|) l (𝓝 0) := by
  have hs (i : α) := (hq1.summable.of_nonneg_of_le
    (fun z => le_min (hp i z) (hq z)) (fun z => min_le_right (p i z) (q z))).hasSum
  have h1 : Tendsto (fun i => ∑' z, min (p i z) (q z)) l (𝓝 1) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨s,he⟩ := (hq1.eventually (lt_mem_nhds ha)).exists
      have hl := tendsto_finset_sum s (fun z _ => (h z).min (tendsto_const_nhds (x:=q z)))
      simp only [min_self] at hl
      exact (hl.eventually (lt_mem_nhds he)).mono fun i hi => hi.trans_le
        (sum_le_hasSum s (fun z _ => le_min (hp i z) (hq z)) (hs i))
    intro a ha
    exact .of_forall fun i => lt_of_le_of_lt
      (hasSum_le (fun z => min_le_right (p i z) (q z)) (hs i) hq1) ha
  have h2 := (h1.const_mul 2).const_sub 2
  rw [mul_one,sub_self] at h2
  refine h2.congr fun i => ?_
  have hj := ((hp1 i).add hq1).sub ((hs i).mul_left 2)
  rw [one_add_one_eq_two] at hj
  symm
  apply HasSum.tsum_eq
  refine hj.congr_fun fun z => ?_
  rcases le_total (q z) (p i z) with h1|h1
  · rw [min_eq_right h1,abs_of_nonneg (sub_nonneg.mpr h1)]; ring
  rw [min_eq_left h1,abs_of_nonpos (sub_nonpos.mpr h1)]; ring

end ProductBr.Falling
