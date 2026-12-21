import ProductBr.BlockCost
import ProductBr.Partition

noncomputable section
open Finset Real
namespace ProductBr.Block.Partition

variable {ι A : Type} {S : Finset ι} (b : Partition S) (o : A)
  {C : ℝ} {w : ι → ℝ}

/-- The half-depth is doubled before paying for a block. -/
def load (R : ℕ → ℝ) (j : ℕ) := 2 * b.depth j * R j

lemma cost (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ C) (R : ℕ → ℝ)
    (hR : ∀ j ∈ b.J, 1 ≤ R j)
    (hs : ∀ j ∈ b.J, ((b.B j).card : ℝ) ≤ exp (R j))
    (hW : ∀ j ∈ b.J, ∀ i ∈ b.B j, w i ≤ C * R j) :
    Charge w (b.lower o)
      (exp ((3+C) * ∑ j ∈ b.J, b.load R j)) := by
  let c := fun j => exp ((2+C)*b.load R j)
  let f := fun j => U o (b.B j) (b.depth j)
  have H : ∀ j ∈ b.J, Charge w (f j) (c j) :=
    fun j hj => upper_cost o _ (hR j hj) hc (hs j hj) (hW j hj)
  have G : ∀ j ∈ b.J, Charge w (gap o (b.B j) (b.depth j)) (c j) :=
    fun j hj => gap_cost o _ (hR j hj) (hs j hj) (hW j hj)
  have hU : Charge w (b.upper o) (∏ j ∈ b.J, c j) := Charge.product hw b.J f c H
  have hD : Charge w (b.debit o) (∑ _j ∈ b.J, ∏ j ∈ b.J, c j) := by
    unfold debit
    refine Charge.sum b.J (fun j x => gap o (b.B j) (b.depth j) x *
      ∏ i ∈ b.J.erase j, f i x) (fun _ => ∏ j ∈ b.J, c j) ?_
    intro j hj
    rw [← mul_prod_erase _ c hj]
    exact Charge.mul hw (G j hj) (Charge.product hw _ f c (fun _ h => H _ (mem_erase.mp h).2))
  refine (hU.sub hD).more ?_
  have hJ : (b.J.card : ℝ) ≤ ∑ j ∈ b.J, b.load R j := by
    have e : (b.J.card : ℝ) = ∑ _j ∈ b.J, (1 : ℝ) := by simp
    rw [e]
    refine sum_le_sum fun j hj => ?_
    have ht : (1 : ℝ) ≤ b.depth j := by exact_mod_cast b.pos j hj
    exact one_le_mul_of_one_le_of_one_le (by linarith) (hR j hj)
  have hp : ∏ j ∈ b.J, c j = exp ((2+C) * ∑ j ∈ b.J, b.load R j) := by
    rw [mul_sum,Real.exp_sum]
  rw [sum_const,nsmul_eq_mul,hp,← one_add_mul]
  have he : 1 + (b.J.card : ℝ) ≤ exp (∑ j ∈ b.J, b.load R j) :=
    by linarith [add_one_le_exp (∑ j ∈ b.J, b.load R j)]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

lemma tagged_cost (H : (ι → A) → Prop) (hw : ∀ i, 0 ≤ w i)
    (hc : 0 ≤ C) (R : ℕ → ℝ) (hR : ∀ j ∈ b.J, 1 ≤ R j)
    (hs : ∀ j ∈ b.J, ((b.B j).card : ℝ) ≤ exp (R j))
    (hW : ∀ j ∈ b.J, ∀ i ∈ b.B j, w i ≤ C * R j)
    {d : ℝ} (hsw : ∑ i ∈ S, w i ≤ C * d)
    (hb : ∑ j ∈ b.J, b.load R j ≤ 12 * d) :
    Charge w (fun x => tag o H S x * b.lower o x) (exp ((36+13*C)*d)) := by
  have h : Charge w (tag o H S) (exp (∑ i ∈ S, w i)) := by
    apply Charge.atom S _ (tag_reads _ _ _)
    intro x
    unfold tag; rw [abs_of_nonneg (bit_nn _)]; exact bit_le _
  refine (Charge.mul hw h (b.cost o hw hc R hR hs hW)).more ?_
  rw [← exp_add,exp_le_exp]
  nlinarith only [hsw,mul_le_mul_of_nonneg_left hb (show 0 ≤ 3+C by positivity)]

end ProductBr.Block.Partition
