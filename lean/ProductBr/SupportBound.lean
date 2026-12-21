import ProductBr.Dyadic
import ProductBr.PartitionCost

noncomputable section
open Finset Real
namespace ProductBr.Block

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
  (P : PrimeList ι) (o : A) (D : ι → Law A)
  {C Y : ℝ} {u : ℕ} (hu : 0 < u) (ht : ∀ i, P.cost i ≤ Y)
  (hmin : ∀ i, 1 ≤ P.cost i) (hc : 0 ≤ C)
  (hg : ∀ i, rate o D i ≤ C / P.norm i) (hh : ∀ i, rate o D i ≤ 1/2)

include hmin hc hg hh in
lemma dyadic_loss (S : Finset ι) (hu4 : 4 ≤ (u : ℝ))
    (hcut : exp (2*(4*C)) * (4*C)^2 ≤ √(u:ℝ))
    (j : ℕ) (hj : j ∈ (dyadic P S u hu Y ht).J) :
    let b := dyadic P S u hu Y ht
    (Law.family D).E (gap o (b.B j) (b.depth j)) ≤
      loss u j * (Law.family D).E (emptyTest o (b.B j)) := by
  intro b
  have hr : 0 < radius Y j := lt_of_lt_of_le zero_lt_one (dyadic_min P S hu ht hmin j hj)
  have hsum : ∑ i ∈ b.B j, rate o D i ≤ 4*C :=
    P.block_rate hr hc (b.B j) (fun _ hi => dyadic_member P S hu ht hi) _ hg
  rw [no_hit]
  exact (gap_bound o _ _ D hsum).trans
    ((factorial_gap hu4 (by positivity) hcut).trans (mul_le_mul_of_nonneg_left
      (lower_empty hsum (fun i _ => rate_nn o D i) (fun i _ => hh i)) (loss_nn _ _)))

def decay (u : ℕ) := 2 * exp 2 * exp (-(u*log u)/2)

lemma decay_nn (u : ℕ) : 0 ≤ decay u := by unfold decay; positivity

include hu ht hmin hc hg hh in
lemma support_bound {r : ℝ} (hY : 0 < Y) (hr : 0 ≤ r)
    (hu4 : 4 ≤ (u : ℝ)) (hcut : exp (2*(4*C)) * (4*C)^2 ≤ √(u:ℝ))
    (W : Law (ι → A))
    (hl : Levels W (Law.family D) (fun i => C * P.cost i) r)
    (H : (ι → A) → Prop) (S : Finset ι) (hs : P.scale S ≤ u*Y) :
    let E := fun x => H x ∧ support o x = S
    (Law.family D).pr E - W.pr E ≤
    decay u * (Law.family D).pr E + r * exp ((36+13*C)*(u*Y)) := by
  intro E
  let b := dyadic P S u hu Y ht
  let Z := Law.family D
  let f := fun x => tag o H S x * b.lower o x
  have h0 : 0 ≤ Z.pr E := Z.pr_nn _
  have h1 : Z.pr E - Z.E f ≤ decay u * Z.pr E := by
    refine (b.localized o D H (loss u) (fun i _ => loss_nn u i) ?_).trans ?_
    · exact dyadic_loss P o D hu ht hmin hc hg hh S hu4 hcut
    · exact mul_le_mul_of_nonneg_right (loss_exp b.J u) h0
  have h2 : W.E f ≤ W.pr E := W.mono (b.event_lower o H)
  have hw : ∀ i, 0 ≤ C * P.cost i := fun i => mul_nonneg hc (P.cost_pos i).le
  have htst : Charge (fun i => C * P.cost i) f (exp ((36+13*C)*(u*Y))) := by
    apply b.tagged_cost o H hw hc (radius Y) (dyadic_min P S hu ht hmin)
      (fun j _ => dyadic_card P S hu ht j)
    · exact fun j _ _ hi => mul_le_mul_of_nonneg_left (dyadic_member P S hu ht hi).2 hc
    · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs hc
    · exact budget _ u hu hY.le
  have h3 : Z.E f - W.E f ≤ r * exp ((36+13*C)*(u*Y)) :=
    (abs_sub_le_iff.mp (charge_compare hr hl htst)).2
  change Z.pr E - W.pr E ≤ decay u * Z.pr E + _
  linarith

end ProductBr.Block
