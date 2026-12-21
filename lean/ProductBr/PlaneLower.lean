import ProductBr.PlaneCounts
import ProductBr.PlaneOrbit
import ProductBr.LinearTarget

noncomputable section
open Finset
namespace ProductBr.Form

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype K] [Fintype V] {J : Form K V} {μ : K}

lemma fiber_sum (t : K) :
    (∑ x : Choice J μ, bit (success t x)) ≤
      Fintype.card (Sim (plane K) 1 × Sim J 1) *
        ∑ z : Sim J.plusPlane μ, bit (linearHit z t) := by
  rw [← sum_fiberwise univ assembled (fun x : Choice J μ => bit (success t x)),mul_sum]
  apply sum_le_sum
  intro z _
  by_cases h : linearHit z t
  · rw [bit_yes h,mul_one,sum_bit]
    have e : (univ.filter (fun x : Choice J μ => assembled x = z)).filter (success t) =
        univ.filter (fun x => success t x ∧ assembled x = z) := by
      ext x; simp [and_comm]
    rw [e]
    exact_mod_cast fiber_count t z
  rw [bit_no h,mul_zero]
  refine le_of_eq (sum_eq_zero ?_)
  intro x hx
  exact bit_no fun ht => h ((mem_filter.mp hx).2 ▸ assembled_hits ht)

lemma uniform_factor {Ω : Type} [Fintype Ω] [Nonempty Ω] (A : Ω → Prop) :
    (Fintype.card Ω:ℝ) * (Law.uniform Ω).pr A = ∑ i, bit (A i) := by
  rw [Law.uniform_pr,sum_bit,mul_div_cancel₀ _ (by positivity)]

lemma plane_probability [Nonempty (Sim J μ)] [Nonempty (Sim (plane K) μ)]
    [Nonempty (Sim J.plusPlane μ)] (hμ : μ ≠ 0) (t : K) :
    (Law.uniform (Sim (plane K) μ)).pr (fun a => Plane.tr a = t) *
    (Law.uniform (Sim J μ)).pr (fun b => ¬linearHit b t) ≤
    (Law.uniform (Sim J.plusPlane μ)).pr (fun z => linearHit z t) := by
  let G := Sim J.plusPlane μ
  let A := Sim (plane K) μ
  let B := Sim J μ
  have e : (∑ x : Choice J μ, bit (success t x)) =
      Fintype.card (Sim J.plusPlane 1) *
      ((∑ a : A, bit (Plane.tr a = t)) * (∑ b : B, bit (¬linearHit b t))) := by
    unfold Choice success
    simp only [Fintype.sum_prod_type,bit_and,← mul_sum,← sum_mul,sum_const,card_univ,nsmul_eq_mul]
    exact mul_left_comm _ _ _
  have h := fiber_sum (J := J) (μ := μ) t
  rw [e,Fintype.card_prod,
    ← Fintype.card_congr (torsor (Classical.arbitrary G) hμ),
    ← Fintype.card_congr (torsor (Classical.arbitrary A) hμ),
    ← Fintype.card_congr (torsor (Classical.arbitrary B) hμ),
    ← uniform_factor (Ω := A) (fun a => Plane.tr a = t),
    ← uniform_factor (Ω := B) (fun b => ¬linearHit b t),
    ← uniform_factor (Ω := G) (fun z => linearHit z t),Nat.cast_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card G:ℝ)*Fintype.card A*Fintype.card B
    by positivity)
  convert h using 1 <;> ring

theorem plane_lower [Nonempty (Sim J μ)] [Nonempty (Sim J.plusPlane μ)]
    [NeZero (2:K)] (witt : Witt J) (hμ : μ ≠ 0) (t : K) :
    (1 - 1/((Fintype.card K:ℝ)-1))/((Fintype.card K:ℝ)+1) ≤
    (Law.uniform (Sim J.plusPlane μ)).pr (fun F => linearHit F t) := by
  haveI := Plane.hasSim hμ
  refine le_trans ?_ (plane_probability (J := J) hμ t)
  rw [show (fun b : Sim J μ => ¬linearHit b t) =
    (fun b => ¬ (fun z => linearHit z t) b) from rfl,Law.pr_not]
  rw [div_eq_inv_mul,← one_div]
  have hq := order_lower K
  have h0 : 0 ≤ 1 - 1/((Fintype.card K:ℝ)-1) :=
    sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  exact mul_le_mul (Plane.trace_lower hμ t)
    (sub_le_sub le_rfl (single_target witt hμ t)) h0 (Law.pr_nn _ _)

end ProductBr.Form
