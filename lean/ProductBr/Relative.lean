import ProductBr.GaussianRest

noncomputable section
open Real Filter Topology
namespace ProductBr.Normal

def main (b : Bool) (t x : ℝ) := bar x * exp (cube b t x)
def lower (p : ℝ) := exp (-slack p) * (1-residual p)
def upper (p : ℝ) := exp (2*slack p) + normC * residual p * exp (slack p)

theorem main_pos (b : Bool) (t x : ℝ) : 0 < main b t x := mul_pos (positive x) (exp_pos _)

theorem relative_bounds {p t x : ℝ} (H : Tube p t x) (b : Bool) :
    lower p ≤ prob b t x / main b t x ∧ prob b t x / main b t x ≤ upper p := by
  obtain ⟨hx,hxy,hy,_⟩ := H.bounds
  obtain ⟨hl,hu⟩ := interval_est b H.std hx hxy hy.le (H.stirling b)
  rw [le_div_iff₀ (main_pos b t x),div_le_iff₀ (main_pos b t x),main]
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl H.normal_rest) (exp_pos _).le).trans hl)
    rw [lower,sub_eq_add_neg (cube _ _ _),exp_add]
    exact le_of_eq (by ring)
  refine hu.trans ((add_le_add (mul_le_mul_of_nonneg_left H.step_upper (exp_pos _).le)
    (H.poisson_rest b)).trans ?_)
  rw [upper,two_mul,exp_add,exp_add]
  exact le_of_eq (by ring)

lemma residual_small : Tendsto residual atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).add
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3)).const_mul 4
  unfold residual
  simpa only [pow_zero,one_mul,mul_assoc,add_mul,add_zero,mul_zero] using h

lemma lower_limit : Tendsto lower atTop (𝓝 1) := by
  simpa using (slack_small.neg.rexp.mul (residual_small.const_sub 1))

lemma upper_limit : Tendsto upper atTop (𝓝 1) := by
  simpa using ((slack_small.const_mul 2).rexp.add
    ((residual_small.const_mul normC).mul slack_small.rexp))

theorem stirling_relative {α : Type} {l : Filter α} {p t x : α → ℝ}
    (hp : Tendsto p l atTop) (h : ∀ᶠ i in l, Tube (p i) (t i) (x i)) (b : α → Bool) :
    Tendsto (fun i => prob (b i) (t i) (x i) / main (b i) (t i) (x i)) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lower_limit.comp hp)
    (upper_limit.comp hp) ?_ ?_
  · exact h.mono fun i hi => (relative_bounds hi (b i)).1
  exact h.mono fun i hi => (relative_bounds hi (b i)).2

end ProductBr.Normal
