import ProductBr.Frozen

noncomputable section
open Finset
namespace ProductBr.Profile

open scoped Classical

variable {K : Type} [Field K] {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
  {f : Ω → Profile K} {g : Λ → Profile K} {P : Law Ω} {D : Law Λ}
  {q d : ℝ} {μ : K}

lemma Regular.product_main (h : Regular P f q d) (h' : Regular D g q d) (t : K) :
    |P.pr (fun x => t ∈ (f x).lin) * D.pr (fun y => t ∈ (g y).lin) - 1/q^2| ≤
      12/q^3 := by
  let x := P.pr (fun z => t ∈ (f z).lin)
  let y := D.pr (fun z => t ∈ (g z).lin)
  have hx : 0 ≤ x := P.pr_nn _
  have hp : 0 < q := by linarith [h.hq]
  calc
    _ = |x*(y-1/q) + (x-1/q)*(1/q)| := by congr 1; change x*y - 1/q^2 = _; ring
    _ ≤ |x| * |y-1/q| + |x-1/q| * |1/q| := by
      simpa only [abs_mul] using abs_add_le (x*(y-1/q)) ((x-1/q)*(1/q))
    _ ≤ 2/q*(4/q^2) + (4/q^2)*(1/q) := by
      rw [abs_of_nonneg hx,abs_of_nonneg (show 0 ≤ 1/q by positivity)]
      exact add_le_add
        (mul_le_mul (h.upper t) (h'.main t) (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right (h.main t) (by positivity))
    _ = _ := by ring

lemma Regular.score_mean [Fintype K] [NeZero (2:K)] (h : Regular P f q d)
    (h' : Regular D g q d) (hq : (Fintype.card K:ℝ) = q) (hμ : μ ≠ 0) (c : Label) :
    |(P.pair D).E (fun z => score μ c (f z.1) (g z.2)) - density c/q| ≤ 14/q^2 := by
  let a := fun t => bit (accepts c μ t)
  let X := fun t => P.pr (fun x => t ∈ (f x).lin)
  let Y := fun t => D.pr (fun x => t ∈ (g x).lin)
  have hp : 0 < q := by linarith [h.hq]
  have he : (P.pair D).E (fun z => score μ c (f z.1) (g z.2)) =
      ∑ t, X t * Y t * a t := by
    simp only [score,bit_and,← mul_assoc]
    rw [(P.pair D).sum univ (fun t z =>
      bit (t ∈ (f z.1).lin) * bit (t ∈ (g z.2).lin) * a t)]
    apply sum_congr rfl
    intro t _
    rw [Law.mulR,P.pair_mul D (fun x => bit (t ∈ (f x).lin)) (fun y => bit (t ∈ (g y).lin))]
    rfl
  have hb : |∑ t, (X t * Y t - 1/q^2) * a t| ≤ 12/q^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [show 12/q^2 = q*(12/q^3) by field_simp]
    refine sum_budget (by simpa using hq.le) (by positivity) fun t _ => ?_
    rw [abs_mul,abs_of_nonneg (show 0 ≤ a t from bit_nn _)]
    simpa using mul_le_mul (h.product_main h' t) (bit_le (accepts c μ t))
      (bit_nn _) (by positivity : 0 ≤ 12/q^3)
  have ha := accepted hμ c
  rw [hq] at ha
  rw [he,show (∑ t, X t * Y t * a t) - density c/q =
      (∑ t, (X t * Y t - 1/q^2) * a t) + ((∑ t, a t) - density c*q)/q^2 by
        simp_rw [sub_mul]
        rw [sum_sub_distrib,← mul_sum]
        field_simp
        ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_nonneg (sq_nonneg q)]
  exact (add_le_add hb (div_le_div_of_nonneg_right ha (sq_nonneg _))).trans_eq (by ring)

theorem Regular.marginal [Fintype K] [NeZero (2:K)] (h : Regular P f q d)
    (h' : Regular D g q d) (hq : (Fintype.card K:ℝ) = q) (hμ : μ ≠ 0) (c : Label) :
    |(P.pair D).pr (fun z => hits μ c (f z.1) (g z.2)) - density c/q| ≤ 20*d^2/q^2 := by
  let B := fun x y => hits μ c (f x) (g y)
  let S := fun x y => score μ c (f x) (g y)
  have h1 : |P.E (fun x => D.pr (B x)) - P.E (fun x => D.E (S x))| ≤ 4*d^2/q^2 := by
    rw [← P.sub]
    exact (P.abs_le _).trans (P.upper fun x => h'.frozen_score (h.size x) μ c)
  have h2 := h.score_mean h' hq hμ c
  rw [Law.pr_pair]
  rw [Law.pair_E] at h2
  refine (abs_sub_le _ (P.E (fun x => D.E (S x))) _).trans
    ((add_le_add h1 h2).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [h.hd]) (sq_nonneg q)

theorem Regular.double (h : Regular P f q d) (h' : Regular D g q d)
    {b c : Bool} (hne : b ≠ c) (μ : K) :
    (P.pair D).pr (fun z => hits μ (some b) (f z.1) (g z.2) ∧
      hits μ (some c) (f z.1) (g z.2)) ≤ 20*d^2/q^2 := by
  rw [Law.pr_pair]
  refine (P.upper (fun x => h'.both (h.size x) hne μ)).trans ?_
  rw [show d*(d*(4/q^2)) = 4*d^2/q^2 by ring]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg d]) (sq_nonneg q)

end ProductBr.Profile
