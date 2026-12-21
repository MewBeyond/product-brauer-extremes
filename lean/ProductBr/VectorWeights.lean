import ProductBr.MaskVector
import ProductBr.Maximal

noncomputable section
open Finset Real
namespace ProductBr.Poi

variable {κ : Type} [Fintype κ] [DecidableEq κ] {P : Law (Finset κ)}
  {r q C s : ℝ} (N : ℕ)

theorem vector_mgf (κ : Type) [Fintype κ] [DecidableEq κ] (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (vector N κ hr).E (fun y => exp (s * amount y)) ≤
      exp (Fintype.card κ * r * (exp s - 1)) := by
  let f := fun (_ : κ) (j : Cap N) => exp (s * j.val)
  have he : ∀ y : κ → Cap N, exp (s * amount y) = ∏ i, f i (y i) := by
    intro y
    rw [amount,mul_sum,exp_sum]
  simp_rw [he]
  rw [vector,Law.family_E]
  refine (prod_le_prod (fun _ _ => Law.nonneg _ fun _ => (exp_pos _).le)
    (fun _ _ => cap_mgf N hr hs)).trans_eq ?_
  rw [prod_const,card_univ,← exp_nat_mul,mul_assoc]

lemma vector_empty (hr : 0 ≤ r) :
    (vector N κ hr).w (encode N ∅) = exp (-(Fintype.card κ * r)) := by
  change (∏ i, (censored N hr).w (encode N (∅:Finset κ) i)) = _
  have he : ∀ i, (censored N hr).w (encode N (∅:Finset κ) i) = exp (-r) := by
    intro i
    rw [weight _ _ _ (by simp [encode,cap])]
    simp [encode,cap]
  simp_rw [he]
  rw [prod_const,card_univ,← exp_nat_mul,mul_neg]

lemma vector_single (hr : 0 ≤ r) (j : κ) :
    (vector N κ hr).w (encode N {j}) = exp (-(Fintype.card κ * r))*r := by
  change (∏ i, (censored N hr).w (encode N {j} i)) = _
  have he : ∀ i, (censored N hr).w (encode N {j} i) =
      exp (-r) * if i = j then r else 1 := by
    intro i
    rw [weight _ _ _ (by
      by_cases h : i = j <;> simp [encode,cap,h])]
    by_cases h : i = j <;> simp [encode,cap,h]
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ,← exp_nat_mul,mul_neg]
  simp

theorem cover_zero (h : Pattern P q r C) :
    1 - Fintype.card κ * (r + C/q^2) ≤
    Joint.common (encoded N P) (vector N κ h.main) (encode N ∅) := by
  rw [Joint.common,encoded_atom,vector_empty]
  refine le_min h.empty (le_trans ?_ (add_one_le_exp _))
  rw [mul_add]
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card κ)) (div_nonneg h.err (sq_nonneg q))]

theorem cover_one (h : Pattern P q r C) (j : κ) :
    r - (Fintype.card κ + 1)*(C+1)/q^2 ≤
    Joint.common (encoded N P) (vector N κ h.main) (encode N {j}) := by
  rw [Joint.common,encoded_atom,vector_single]
  have hc := h.err
  have hq := h.size
  have hq' : 0 < q := by linarith
  have hk : (0:ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  refine le_min (le_trans (sub_le_sub_left ?_ _) (h.atom j))
    (le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) h.main))
  · gcongr; linarith
  have h1 := pow_le_pow_left₀ h.main h.freq 2
  have h2 : (Fintype.card κ:ℝ)*r^2 ≤ (Fintype.card κ + 1)*(C+1)/q^2 := by
    refine (mul_le_mul_of_nonneg_left h1 hk).trans ?_
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith

end ProductBr.Poi
