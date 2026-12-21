import ProductBr.SieveBlock

noncomputable section
open Finset Real
namespace ProductBr

variable {ι : Type}

lemma exp_small_drop {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    exp (-(2*x)) ≤ 1 - x := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he := add_one_le_exp (2*x)
  nlinarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ 1-x by linarith),hx,hu]

lemma lower_empty {s : Finset ι} {f : ι → ℝ} {C : ℝ} (h : ∑ i ∈ s, f i ≤ C)
    (hn : ∀ i ∈ s, 0 ≤ f i) (hu : ∀ i ∈ s, f i ≤ 1/2) :
    exp (-(2*C)) ≤ ∏ i ∈ s, (1-f i) := by
  calc
    _ ≤ exp (∑ i ∈ s, -(2*f i)) := by
      rw [Real.exp_le_exp,sum_neg_distrib,← mul_sum]
      linarith
    _ ≤ _ := by
      rw [Real.exp_sum]
      exact prod_le_prod (fun _ _ => (exp_pos _).le)
        (fun i hi => exp_small_drop (hn i hi) (hu i hi))

lemma telescope [DecidableEq ι] (s : Finset ι) (a b c : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, a i ≤ b i)
    (hc : ∀ i ∈ s, b i - a i ≤ c i) :
    (∏ i ∈ s, b i) - (∏ i ∈ s, a i) ≤
    ∑ i ∈ s, c i * ∏ j ∈ s.erase i, b j := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have H := ih (fun j h => hn j (mem_insert_of_mem h))
      (fun j h => hl j (mem_insert_of_mem h)) (fun j h => hc j (mem_insert_of_mem h))
    rw [prod_insert hi,prod_insert hi,sum_insert hi,erase_insert hi]
    have he : (∑ j ∈ s, c j * ∏ k ∈ (insert i s).erase j, b k) =
        b i * ∑ j ∈ s, c j * ∏ k ∈ s.erase j, b k := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [erase_insert_of_ne (show i ≠ j from fun r => hi (r.symm ▸ hj)),
        prod_insert (show i ∉ s.erase j from fun h => hi (mem_erase.mp h).2)]
      ring
    rw [he]
    have hb := prod_le_prod (s := s) (fun j h => hn j (mem_insert_of_mem h))
      (fun j h => hl j (mem_insert_of_mem h))
    have hb0 : 0 ≤ ∏ j ∈ s, b j :=
      (prod_nonneg (fun j h => hn j (mem_insert_of_mem h))).trans hb
    have ha0 := hn i (mem_insert_self _ _)
    have hai := hl i (mem_insert_self _ _)
    have hci := hc i (mem_insert_self _ _)
    nlinarith only [mul_le_mul_of_nonneg_left H (ha0.trans hai),
      mul_le_mul_of_nonneg_right hci hb0,
      mul_nonneg (sub_nonneg.mpr hai) (sub_nonneg.mpr hb)]

lemma prod_with_error (s : Finset ι) (p u e : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hu : ∀ i ∈ s, 0 ≤ u i)
    (h : ∀ i ∈ s, u i ≤ p i + e i * p i) :
    (∏ i ∈ s, u i) ≤ exp (∑ i ∈ s, e i) * ∏ i ∈ s, p i := by
  rw [Real.exp_sum,← prod_mul_distrib]
  refine prod_le_prod hu fun i hi => ?_
  have H := mul_le_mul_of_nonneg_right (add_one_le_exp (e i)) (hp i hi)
  linarith [h i hi]

lemma error_prod_sum [DecidableEq ι] (s : Finset ι) (p u g e : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hu : ∀ i ∈ s, p i ≤ u i)
    (h : ∀ i ∈ s, u i - p i ≤ g i) (hd : ∀ i ∈ s, g i ≤ e i * p i)
    (he : ∀ i ∈ s, 0 ≤ e i) :
    (∑ i ∈ s, g i * ∏ j ∈ s.erase i, u j) ≤
    (∑ i ∈ s, e i) * exp (∑ i ∈ s, e i) * ∏ j ∈ s, p j := by
  have nn := fun i hi => (hp i hi).trans (hu i hi)
  have h1 := prod_with_error s p u e hp nn fun i hi =>
    sub_le_iff_le_add'.mp ((h i hi).trans (hd i hi))
  refine (show (∑ i ∈ s, g i * ∏ j ∈ s.erase i, u j) ≤
      (∑ i ∈ s, e i) * ∏ j ∈ s, u j from ?_).trans ?_
  · rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_prod_erase _ u hi,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((hd i hi).trans (mul_le_mul_of_nonneg_left (hu i hi) (he i hi)))
      (prod_nonneg fun j hj => nn j (mem_erase.mp hj).2)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (sum_nonneg he)

end ProductBr
