import ProductBr.Allowance

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr.Fast

variable {α : Type} {l : Filter α} {Q : α → ℕ} {B : α → ℝ}
variable {C rho : ℝ} (R : Track l Q B)
include R

lemma Track.bias {μ : α → ℝ} {A : ℝ} (hc : 1 ≤ C)
    (hb : ∀ᶠ i in l, |μ i - rho*log (length (Q i) C (depth (B i)))| ≤ A) :
    Tendsto (fun i => (μ i-rho*Time.scale (Q i))/tolerance (B i)) l (𝓝 0) := by
  have h1 : Tendsto (fun i =>
      (μ i-rho*log (length (Q i) C (depth (B i)))) / tolerance (B i)) l (𝓝 0) := by
    refine squeeze_zero ((tendsto_const_nhds (x:=A)).div_atTop (tol_top R.speed)) ?_
    filter_upwards [hb] with i hi
    rw [abs_div,abs_of_pos (tol_pos _)]
    exact div_le_div_of_nonneg_right hi (tol_pos _).le
  have h2 := ((tendsto_const_nhds (x:=log (scale C))).div_atTop (tol_top R.speed)).add
    (log_small R.speed)
  have h3 := h1.sub (h2.const_mul rho)
  rw [add_zero,mul_zero,sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [R.ready.log_length hc] with i hi
  rw [hi]
  ring

lemma Track.residual_tiny (C : ℝ) :
    ∀ᶠ i in l, residual (Q i) C ≤ 1 := by
  have h := R.ready.residual_small (Rate.const R.ready.weight_top zero_lt_one) C
  simpa only [div_one] using h.eventually_le_const zero_lt_one

omit R in
lemma tol_bound {μ m : α → ℝ}
    (h : Tendsto (fun i => (μ i-m i)/tolerance (B i)) l (𝓝 0)) :
    ∀ᶠ i in l, |μ i-m i| ≤ tolerance (B i)/2 := by
  have he := h.abs
  rw [abs_zero] at he
  filter_upwards [he.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with i hi
  rw [abs_div,abs_of_pos (tol_pos _),div_le_iff₀ (tol_pos _)] at hi
  linarith

end ProductBr.Fast
