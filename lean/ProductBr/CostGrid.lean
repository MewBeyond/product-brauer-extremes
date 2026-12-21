import ProductBr.MatchEstimate
import ProductBr.Parallel
import ProductBr.CoupledWord
import ProductBr.Deviation

noncomputable section
open Finset Real
namespace ProductBr.Poi

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {L : PrimeList ι} {P : ι → Law (Finset κ)} {r : ι → ℝ} {C : ℝ}
  (N : ℕ) (h : ∀ i, Pattern (P i) (L.norm i) (r i) C)

def joining : Joint (Law.family fun i => encoded N (P i)) (grid N (fun i => (h i).main) κ) :=
  Joint.parallel fun i => Joint.maximal (encoded N (P i)) (vector N κ (h i).main)

def gap (w : (ι → κ → Cap N) × (ι → κ → Cap N)) : ℝ :=
  ∑ i, dist (w.1 i) (w.2 i)

def columns (y : ι → κ → Cap N) (j : κ) : ℝ := ∑ i, ((y i j).val:ℝ)

omit [DecidableEq ι] [DecidableEq κ] in
lemma max_le_gap (w : (ι → κ → Cap N) × (ι → κ → Cap N)) (j : κ) :
    |columns N w.1 j - columns N w.2 j| ≤ gap N w := by
  rw [columns,columns,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => component _ _ j)

theorem joint_exp (hc : 0 ≤ C) {s : ℝ} (hs : 0 ≤ s) :
    (joining N h).dist.E (fun w => exp (s * gap N w)) ≤
      exp (2 * constant (Fintype.card κ) C * exp (s*(Fintype.card κ + 2))) := by
  let J := fun i => Joint.maximal (encoded N (P i)) (vector N κ (h i).main)
  simp only [gap,mul_sum,exp_sum]
  rw [joining,Joint.parallel_E J (fun _ z => exp (s * dist z.1 z.2))]
  refine (prod_le_prod (s:=univ) (fun i _ => Law.nonneg _ (fun _ => (exp_pos _).le))
    (fun i _ => cost_bound N (h i) hs)).trans ?_
  rw [← exp_sum,exp_le_exp]
  simp_rw [div_eq_mul_inv,← inv_pow,← mul_sum]
  have hk := constant_nn (Nat.cast_nonneg (α:=ℝ) (Fintype.card κ)) hc
  exact (mul_le_mul_of_nonneg_left (L.squares univ) (by positivity)).trans_eq (by ring)

def penalty (k C u : ℝ) :=
  exp (2 * constant k C * u - log u / (k+2) * u)

theorem joint_error (hc : 0 ≤ C) {u : ℝ} (hu : 1 ≤ u) :
    Link (Law.family (fun i => encoded N (P i))) (grid N (fun i => (h i).main) κ)
      (columns N) (columns N) u (penalty (Fintype.card κ) C u) := by
  let s := log u / ((Fintype.card κ:ℝ) + 2)
  have hs : 0 ≤ s := div_nonneg (log_nonneg hu) (by positivity)
  let J := joining N h
  refine ⟨J,?_⟩
  have h1 := joint_exp N h hc hs
  have he : exp (s * (Fintype.card κ + 2)) = u := by
    unfold s
    rw [div_mul_cancel₀ _ (by positivity),exp_log (by linarith)]
  rw [he] at h1
  rw [penalty,exp_sub,le_div_iff₀' (exp_pos _)]
  refine (J.dist.markov (fun w => (exp_pos (s * gap N w)).le) ?_).trans h1
  intro w hn
  apply exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_left (le_of_not_gt fun ht => hn ?_) hs
  exact fun j => (max_le_gap _ w j).trans ht.le

theorem identify (P : ι → Law (Finset κ)) :
    Link (Law.family P) (Law.family (fun i => encoded N (P i)))
      tally (columns N) 0 0 := by
  unfold encoded
  rw [← Law.push P (fun _ => encode N)]
  apply Link.observe
  simp [columns,tally,Law.pr]

theorem coupled_grid (hc : 0 ≤ C) {u : ℝ} (hu : 1 ≤ u) :
    Link (Law.family P) (grid N (fun i => (h i).main) κ)
      tally (columns N) u (penalty (Fintype.card κ) C u) := by
  simpa only [zero_add] using (identify N P).chain (joint_error N h hc hu)

end ProductBr.Poi
