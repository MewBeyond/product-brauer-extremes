import ProductBr.SupportBound
import ProductBr.Rankin

noncomputable section
open Finset Real
namespace ProductBr

open scoped Classical

/-- Total variation in the event convention. -/
def Variation {Ω : Type} [Fintype Ω] (P Q : Law Ω) (r : ℝ) : Prop :=
  ∀ A, |P.pr A - Q.pr A| ≤ r

lemma variation_of_lower {Ω : Type} [Fintype Ω] {P Q : Law Ω} {r : ℝ}
    (h : ∀ A, Q.pr A - P.pr A ≤ r) : Variation P Q r := by
  intro A
  have ha := h (fun x => ¬A x)
  rw [Law.pr_not,Law.pr_not] at ha
  exact abs_sub_le_iff.mpr ⟨by linarith,h A⟩

namespace Block
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
  (P : PrimeList ι) (o : A) (D : ι → Law A)

lemma slices (Z : Law (ι → A)) (H : (ι → A) → Prop) (s : Finset (Finset ι)) :
    (∑ S ∈ s, Z.pr fun x => H x ∧ support o x = S) =
    Z.pr (fun x => H x ∧ support o x ∈ s) := by
  unfold Law.pr
  rw [← Z.sum s (fun S x => bit (H x ∧ support o x = S))]
  apply Z.cong; intro x
  by_cases h : H x <;> simp [bit,h]

lemma support_union (s : Finset (Finset ι)) (W : Law (ι → A)) (H : (ι → A) → Prop)
    {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ S ∈ s, let E := fun x => H x ∧ support o x = S
      (Law.family D).pr E - W.pr E ≤ a * (Law.family D).pr E + b) :
    (Law.family D).pr H - W.pr H ≤
    (Law.family D).pr (fun x => support o x ∉ s) + a + s.card*b := by
  let Z := Law.family D
  let V := fun S x => H x ∧ support o x = S
  have Hs : (∑ S ∈ s, (Z.pr (V S) - W.pr (V S))) ≤
      ∑ S ∈ s, (a * Z.pr (V S) + b) := sum_le_sum h
  simp only [V,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    slices] at Hs
  have h1 := W.pr_mono (A := fun x => H x ∧ support o x ∈ s) (B := H) (fun _ h => h.1)
  have h2 := mul_le_of_le_one_right ha (Z.pr_le (fun x => H x ∧ support o x ∈ s))
  have h3 : Z.pr H ≤ Z.pr (fun x => H x ∧ support o x ∈ s) +
      Z.pr (fun x => support o x ∉ s) := by
    unfold Law.pr; rw [← Z.add]
    apply Z.mono; intro x
    by_cases he : support o x ∈ s
    · simp [he]
    simpa [he] using bit_le (H x)
  change Z.pr H - W.pr H ≤ Z.pr _ + _ + _
  linarith

def sieveError (u : ℕ) (Y C r : ℝ) : ℝ :=
  exp (-(u*log u)/2 + C*√u*log u) + decay u +
    r * exp ((37+13*C)*(u*Y))

/-- A finite bound. The same argument applies to any array with one fixed end
because there is no restriction on the rest of each local law. -/
theorem kubilius {u : ℕ} {Y C r : ℝ} (hY : 0 < Y) (hc : 0 ≤ C) (hr : 0 ≤ r)
    (hu4 : 4 ≤ (u : ℝ)) (hcut : exp (2*(4*C)) * (4*C)^2 ≤ √(u:ℝ))
    (hmin : ∀ i, 1 ≤ P.cost i) (ht : ∀ i, P.cost i ≤ Y)
    (hg : ∀ i, rate o D i ≤ C / P.norm i) (hh : ∀ i, rate o D i ≤ 1/2)
    (W : Law (ι → A))
    (hl : Levels W (Law.family D) (fun i => C * P.cost i) r) :
    Variation W (Law.family D) (sieveError u Y C r) := by
  let s := univ.filter (fun S => P.scale S ≤ u*Y)
  have hS : ∀ S, S ∈ s ↔ P.scale S ≤ u*Y := by simp [s]
  have hu : 0 < u := by exact_mod_cast (by linarith : 0 < (u:ℝ))
  apply variation_of_lower; intro H
  refine (support_union o D s W H (decay_nn u)
    (b := r * exp ((36+13*C)*(u*Y)))
    (fun S h => support_bound P o D hu ht hmin hc hg hh hY hr hu4 hcut W hl H S
      ((hS S).mp h))).trans ?_
  unfold sieveError
  refine add_le_add (add_le_add_right ?_ _) ?_
  · simp only [hS,not_le]
    exact rankin P o D hY (by linarith) hc ht hg
  · have h := P.count_supports (s := s) (fun S h => (hS S).mp h)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hr
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))

end Block

end ProductBr
