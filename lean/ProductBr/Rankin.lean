import ProductBr.Partition
import ProductBr.PrimeFactorial
import ProductBr.Deviation

noncomputable section
open Finset Real
namespace ProductBr

open scoped Classical

lemma exp_loss (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [exp_neg,inv_mul_cancel₀ (exp_pos x).ne'] at h
  linarith

lemma exp_markov {Ω : Type} [Fintype Ω] (P : Law Ω) (X : Ω → ℝ) (z t : ℝ)
    (ht : 0 ≤ t) :
    P.pr (fun x => z < X x) ≤ P.E (fun x => exp (t*X x)) / exp (t*z) := by
  rw [le_div_iff₀ (exp_pos _),mul_comm]
  exact P.markov (fun _ => (exp_pos _).le) fun x hx =>
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le ht)

namespace Block
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
  (P : PrimeList ι) (o : A) (D : ι → Law A)

lemma laplace (t : ℝ) :
    (Law.family D).E (fun x => exp (t * P.scale (support o x))) =
    ∏ i, (1 + rate o D i * (exp (t * P.cost i) - 1)) := by
  let f : ι → A → ℝ := fun i a => 1 + bit (a ≠ o) * (exp (t*P.cost i)-1)
  have h : (fun x => exp (t * P.scale (support o x))) =
      (fun x : ι → A => ∏ i, f i (x i)) := by
    funext x
    rw [PrimeList.scale,mul_sum,Real.exp_sum,support,prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases he : x i = o <;> simp [he,f]
  rw [h,Law.family_E D f]
  refine prod_congr rfl ?_
  intro i _
  unfold f
  rw [Law.add,Law.const,Law.mulR]
  rfl

lemma laplace_bound {Y t C : ℝ} (hY : 0 < Y) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (hp : ∀ i, P.cost i ≤ Y) (hg : ∀ i, rate o D i ≤ C / P.norm i) :
    (Law.family D).E (fun x => exp (t * P.scale (support o x))) ≤
      exp ((C*t*exp (t*Y)) * (2*Y)) := by
  rw [laplace]
  have h0 : 0 ≤ C*t*exp (t*Y) := by positivity
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (P.weighted hY.le univ (fun i _ => hp i)) h0))
  rw [mul_sum,Real.exp_sum]
  refine prod_le_prod ?_ ?_
  · intro i _
    have hx := Real.one_le_exp_iff.mpr (mul_nonneg ht (P.cost_pos i).le)
    exact add_nonneg zero_le_one (mul_nonneg (rate_nn o D i) (sub_nonneg.mpr hx))
  intro i _
  refine le_trans ?_ (add_one_le_exp _)
  rw [add_comm]
  apply add_le_add_right
  have hx := mul_nonneg ht (P.cost_pos i).le
  have h1 := exp_loss (t*P.cost i)
  have h2 := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hp i) ht)
  refine (mul_le_mul (hg i) (h1.trans (mul_le_mul_of_nonneg_left h2 hx))
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx)) (div_nonneg hc (P.pos i).le)).trans ?_
  exact le_of_eq (by ring)

lemma rankin {Y u C : ℝ} (hY : 0 < Y) (hu : 1 ≤ u) (hc : 0 ≤ C)
    (hp : ∀ i, P.cost i ≤ Y) (hg : ∀ i, rate o D i ≤ C / P.norm i) :
    (Law.family D).pr (fun x => u*Y < P.scale (support o x)) ≤
    exp (-(u*log u)/2 + C*√u*log u) := by
  have hu0 : 0 < u := by linarith
  let t := log u / (2*Y)
  have ht : 0 ≤ t := div_nonneg (log_nonneg hu) (by positivity)
  refine (exp_markov (Law.family D) (fun x => P.scale (support o x)) (u*Y) t ht).trans ?_
  refine (div_le_div_of_nonneg_right (laplace_bound P o D hY ht hc hp hg)
    (exp_pos _).le).trans ?_
  rw [← exp_sub, exp_le_exp,show t*Y = log u/2 by unfold t; field_simp,
    exp_half,exp_log hu0]
  exact le_of_eq (by unfold t; field_simp; ring)

end Block

end ProductBr
