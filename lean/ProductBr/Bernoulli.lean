import ProductBr.Laplace

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Tilt

def chance (P : Law Bool) := P.pr fun x => x = true
def factor (p s : ℝ) := 1 + p*(exp s - 1)
def cost (s : ℝ) := (exp s-1)^2 * exp |s|

lemma chance_unit (P : Law Bool) : 0 ≤ chance P ∧ chance P ≤ 1 :=
  ⟨P.pr_nn _,P.pr_le _⟩

lemma factor_min {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (s : ℝ) : exp (-|s|) ≤ factor p s := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  unfold factor
  have h1 : 1 ≤ exp |s| := one_le_exp (abs_nonneg _)
  have h2 : 1 ≤ exp |s| * exp s := by
    rw [← exp_add]
    exact one_le_exp (by linarith [neg_le_abs s])
  nlinarith only [mul_le_mul_of_nonneg_left h2 hp.1,
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp.2)]

lemma factor_pos {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (s : ℝ) : 0 < factor p s :=
  (exp_pos _).trans_le (factor_min hp _)

theorem log_cost {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (s : ℝ) :
    |log (factor p s) - p*(exp s-1)| ≤ cost s * p^2 := by
  have hf := factor_pos hp s
  have hu := log_le_sub_one_of_pos hf
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hf)
  rw [log_inv] at hl
  have he : (factor p s)⁻¹ ≤ exp |s| := by
    have h := one_div_le_one_div_of_le (exp_pos _) (factor_min hp s)
    simpa only [exp_neg,one_div,inv_inv] using h
  have hu' : log (factor p s) - p*(exp s-1) ≤ 0 := by
    unfold factor at hu ⊢
    linarith
  rw [abs_of_nonpos hu']
  calc
    _ ≤ (factor p s)⁻¹ - 1 + p*(exp s-1) := by linarith only [hl]
    _ = (exp s-1)^2 * (factor p s)⁻¹ * p^2 := by
      field_simp
      unfold factor
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (sq_nonneg _)

lemma one_factor (P : Law Bool) (s : ℝ) :
    (P.E fun x => exp (s*bit (x=true))) = factor (chance P) s := by
  have h := P.total
  simp only [Fintype.sum_bool] at h
  rw [chance,P.pr_atom,factor,Law.E,Fintype.sum_bool]
  simp
  linarith

variable {ι : Type} [Fintype ι] (D : ι → Law Bool)

def expected := ∑ i, chance (D i)
def squares := ∑ i, chance (D i)^2
def bernoulliK (s : ℝ) := ∑ i, log (factor (chance (D i)) s)

lemma bernoulli_cost (s : ℝ) :
    |bernoulliK D s - poissonK (expected D) s| ≤ cost s * squares D := by
  rw [bernoulliK,poissonK,expected,sum_mul,← sum_sub_distrib,squares,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => log_cost (chance_unit (D i)) s)

variable [DecidableEq ι]

def coinTail (b : Bool) (z : ℝ) := (Law.family D).pr fun x => z < sign b * successes x

lemma coin_mgf (s : ℝ) :
    ((Law.family D).E fun x => exp (s * successes x)) = exp (bernoulliK D s) := by
  simp only [successes,mul_sum,exp_sum]
  rw [Law.family_E D (fun _ x => exp (s*bit (x=true))),bernoulliK,exp_sum]
  apply prod_congr rfl
  intro i _
  rw [one_factor,exp_log (factor_pos (chance_unit (D i)) _)]

theorem bernoulli_laplace : Laplace (coinTail D) (bernoulliK D) := by
  refine Laplace.of_weights (f:=successes) (Law.family D).nn (fun _ _ => hasSum_fintype _) ?_
  intro s
  rw [← coin_mgf]
  exact hasSum_fintype _

end ProductBr.Tilt
