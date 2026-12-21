import ProductBr.Scheffe

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Falling

variable {Z Ω : Type} [Fintype Ω] (P : Law Ω) (f : Ω → Z)

lemma event_sum (A : Z → Prop) :
    HasSum (fun z => P.pr (fun x => f x = z) * bit (A z)) (P.pr fun x => A (f x)) := by
  classical
  have h := hasSum_sum (s:=univ) (fun x _ => hasSum_ite_eq (f x) (P.w x * bit (A (f x))))
  refine h.congr_fun fun z => ?_
  unfold Law.pr Law.E
  rw [Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : f x = z
  · simp [hx]
  simp [hx,Ne.symm hx]

lemma bounded_sum {q : Z → ℝ} (hq : ∀ z, 0 ≤ q z) (hs : HasSum q 1) (A : Z → Prop) :
    Summable (fun z => q z * bit (A z)) :=
  hs.summable.of_nonneg_of_le (fun z => mul_nonneg (hq z) (bit_nn _))
    (fun z => mul_le_of_le_one_right (hq z) (bit_le _))

lemma event_le {q : Z → ℝ} (hq : ∀ z, 0 ≤ q z) (hs : HasSum q 1) (A : Z → Prop) :
    |P.pr (fun x => A (f x)) - ∑' z, q z * bit (A z)| ≤
      ∑' z, |P.pr (fun x => f x = z)-q z| := by
  have h := (event_sum P f A).sub (bounded_sum hq hs A).hasSum
  have hu := ((push_total P f).summable.sub hs.summable).abs
  have hb (z : Z) : |P.pr (fun x => f x = z) * bit (A z) - q z * bit (A z)| ≤
      |P.pr (fun x => f x = z)-q z| := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (bit_nn _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (bit_le _)
  rw [abs_le]
  exact ⟨hasSum_le (fun z => (abs_le.mp (hb z)).1) hu.hasSum.neg h,
    hasSum_le (fun z => (abs_le.mp (hb z)).2) h hu.hasSum⟩

end ProductBr.Falling
