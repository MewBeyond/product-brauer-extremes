import ProductBr.Charge
import ProductBr.SieveBlock

noncomputable section
open Finset Real
namespace ProductBr.Block

open scoped Classical

variable {ι A : Type} (o : A) {s : Finset ι} {w : ι → ℝ} {C R : ℝ} (k : ℕ)

lemma choose_cost (C R : ℝ) (hs : (s.card : ℝ) ≤ exp R)
    (hw : ∀ i ∈ s, w i ≤ C * R) :
    Charge w (fun x : ι → A => ((size o s x).choose k : ℝ))
      (exp ((1+C) * (k*R))) := by
  have e : (fun x : ι → A => ((size o s x).choose k : ℝ)) =
      (fun x => ∑ t ∈ powersetCard k s, bit (∀ i ∈ t, x i ≠ o)) := by
    funext x; exact active_choose s (fun i => x i ≠ o) k
  rw [e]
  refine (Charge.sum (powersetCard k s) (fun t x => bit (∀ i ∈ t, x i ≠ o))
    (fun _ => exp (k * (C*R))) ?_).more ?_
  · intro t ht
    obtain ⟨h,hk⟩ := mem_powersetCard.mp ht
    refine (Charge.atom t _ ?_ ?_).more ?_
    · intro x y he
      exact congrArg bit (propext (forall_congr' fun i => forall_congr' fun hi =>
        by rw [he i hi]))
    · intro x; rw [abs_of_nonneg (bit_nn _)]; exact bit_le _
    · rw [exp_le_exp]
      refine (sum_le_sum (s := t) (fun i hi => hw i (h hi))).trans ?_
      rw [sum_const,nsmul_eq_mul,hk]
  · rw [sum_const,card_powersetCard,nsmul_eq_mul]
    have h : (s.card.choose k : ℝ) ≤ exp (k*R) := by
      rw [exp_nat_mul]
      exact (show (s.card.choose k : ℝ) ≤ (s.card:ℝ)^k by
        exact_mod_cast Nat.choose_le_pow _ _).trans
          (pow_le_pow_left₀ (by positivity) hs _)
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))

lemma gap_cost (hr : 1 ≤ R) (hs : (s.card : ℝ) ≤ exp R)
    (hw : ∀ i ∈ s, w i ≤ C * R) :
    Charge w (gap o s k) (exp ((2+C)*(2*k*R))) := by
  refine (choose_cost o (2*k) C R hs hw).more ?_
  rw [exp_le_exp]
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) (by linarith))

lemma upper_cost (hr : 1 ≤ R) (hc : 0 ≤ C) (hs : (s.card : ℝ) ≤ exp R)
    (hw : ∀ i ∈ s, w i ≤ C * R) :
    Charge w (U o s k) (exp ((2+C)*(2*k*R))) := by
  have hr0 : 0 ≤ R := by linarith
  let K := 2*k
  refine (Charge.sum (range (K+1)) (fun j (x : ι → A) =>
      (-1:ℝ)^j * ((size o s x).choose j)) (fun _ => exp ((1+C)*(K*R))) ?_).more ?_
  · intro j hj
    apply Charge.scale _ (by simp)
    refine (choose_cost o j C R hs hw).more ?_
    rw [exp_le_exp]
    have hle : (j : ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hr0) (by positivity)
  · rw [sum_const,card_range,nsmul_eq_mul]
    have h : (↑(K+1) : ℝ) ≤ exp (K*R) := by
      rw [exp_nat_mul]
      have h2 : (2:ℝ) ≤ exp R := by linarith [add_one_le_exp R]
      have hp : K+1 ≤ 2^K := Nat.lt_two_pow_self
      exact (show (↑(K+1) : ℝ) ≤ 2^K by exact_mod_cast hp).trans
        (pow_le_pow_left₀ (by norm_num) h2 _)
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
    rw [← exp_add]
    dsimp [K]
    push_cast
    exact le_of_eq (congrArg exp (by ring))

end ProductBr.Block
