import ProductBr.Regime

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr

lemma sqrt_huge {α : Type} {l : Filter α} {t : α → ℝ} (ht : Tendsto t l atTop) :
    Tendsto (fun i => √(t i)) l atTop :=
  (Rate.power ht).root.huge (tendsto_log_atTop.comp ht) (by norm_num)

/-- Common admissibility conditions for an integer sieve depth. -/
structure Depth {α : Type} (l : Filter α) (Q u : α → ℕ) : Prop where
  grow : Tendsto Q l atTop
  diverge : Tendsto (fun i => (u i:ℝ)) l atTop
  small : Tendsto (fun i => u i / Time.scale (Q i)) l (𝓝 0)

namespace Depth

variable {α : Type} {l : Filter α} {Q u : α → ℕ} {d F : ℕ} {C rho : ℝ}
  (H : Depth l Q u)
include H

lemma scale_top : Tendsto (fun i => Time.scale (Q i)) l atTop := Time.grows H.grow

lemma log_top : Tendsto (fun i => log (Q i)) l atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp H.grow)

lemma wide (hc : 1 ≤ C) :
    Tendsto (fun i => length (Q i) C (u i)) l atTop := by
  have hd : 0 < scale C := by unfold scale; linarith
  have hl := ((tendsto_exp_div_pow_atTop 1).comp H.scale_top).atTop_div_const hd
  refine tendsto_atTop_mono' l ?_ hl
  filter_upwards [H.grow.eventually_ge_atTop 2, H.diverge.eventually_gt_atTop 0,
    negligible (H.scale_top.eventually_gt_atTop 0) H.small] with i hi hu he
  simp only [Function.comp_apply,Time.restore hi,pow_one,length,top]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_left (div_nonneg (Time.positive_log hi).le hd.le) hu he

theorem valid (F : ℕ) (hc : 1 ≤ C) : ∀ᶠ i in l, Valid (Q i) F C (u i) := by
  have hd : 0 < scale C := by unfold scale; linarith
  have he := tendsto_exp_atTop.comp (H.log_top.atTop_div_const hd)
  filter_upwards [H.diverge.eventually_ge_atTop 4,
    (sqrt_huge H.diverge).eventually_ge_atTop (exp (2*(4*C))*(4*C)^2),
    (H.wide hc).eventually_ge_atTop 1,he.eventually_ge_atTop (F:ℝ)] with i h₁ h₂ h₃ h₄
  exact ⟨hc,h₁,h₂,h₃,h₄⟩

lemma log_length (hc : 1 ≤ C) : ∀ᶠ i in l,
    log (length (Q i) C (u i)) = Time.scale (Q i) - log (scale C) - log (u i) := by
  have hd : 0 < scale C := by unfold scale; linarith
  filter_upwards [H.grow.eventually_ge_atTop 2,H.diverge.eventually_gt_atTop 0] with i hi hu
  have hp := Time.positive_log hi
  rw [length,top,log_div (by positivity) hu.ne',log_div hp.ne' hd.ne']
  rfl

lemma mean_error (F : ℕ) (hc : 1 ≤ C) (hr : 1/2 ≤ rho ∧ rho ≤ 1) :
    Tendsto (fun i => (mean (Q i) F C (u i) rho - rho*Time.scale (Q i))/(u i:ℝ)) l (𝓝 0) := by
  have h1 : Tendsto (fun i =>
      (mean (Q i) F C (u i) rho - rho*log (length (Q i) C (u i)))/(u i:ℝ)) l (𝓝 0) := by
    refine squeeze_zero ((tendsto_const_nhds (x:=(omitTo F C:ℝ)+12)).div_atTop H.diverge) ?_
    filter_upwards [H.valid F hc] with i hi
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (u i))]
    exact div_le_div_of_nonneg_right (mean_estimate hi hr) (Nat.cast_nonneg _)
  have h2 := ((tendsto_const_nhds (x:=log (scale C))).div_atTop H.diverge).add
    (log_div_self H.diverge)
  have h3 := h1.sub (h2.const_mul rho)
  rw [add_zero,mul_zero,sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [H.log_length hc] with i he
  rw [he]
  ring

lemma relative_mean (F : ℕ) (hc : 1 ≤ C) (hr : 1/2 ≤ rho ∧ rho ≤ 1) :
    Tendsto (fun i => mean (Q i) F C (u i) rho / Time.scale (Q i)) l (𝓝 rho) := by
  have h := ((H.mean_error F hc hr).mul H.small).add_const rho
  rw [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [H.diverge.eventually_gt_atTop 0,H.scale_top.eventually_gt_atTop 0] with i h1 h2
  field_simp
  ring

end Depth

end ProductBr
