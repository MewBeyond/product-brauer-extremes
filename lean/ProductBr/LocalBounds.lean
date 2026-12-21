import ProductBr.Tube

noncomputable section
open Real
namespace ProductBr.Normal.Tube

variable {p t x z : ℝ} (H : Tube p t x)
include H

lemma mesh : p^3/t ≤ 1/p := by
  rw [div_le_div_iff₀ H.std H.pos, one_mul,← pow_succ]
  exact (pow_le_pow_right₀ H.one (by decide : 4 ≤ 8)).trans H.ht

lemma powers (hz : x ≤ z) (hy : z ≤ x+p) :
    4*|z|^4/t^2 ≤ 64/p ∧ |z|/t ≤ 2/p ∧ |z^3-x^3|/(6*t) ≤ 2/p := by
  have hp := H.pos
  have ht := H.std
  have ha := H.band_size hz hy
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 4*(2*p^3)^4/(p^8)^2 := by have := H.ht; gcongr
      _ = 64/p^4 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hp (H.pow 4 (by decide))
  · exact (div_le_div_of_nonneg_right ha ht.le).trans
      (by rw [mul_div_assoc]; linarith [H.mesh,show 2/p = 2*(1/p) by ring])
  calc
    _ ≤ 12*p^7/(6*p^8) := by have := H.ht; have := H.cubic_diff hz hy; gcongr
    _ = _ := by field_simp; ring

theorem stirling (b : Bool) (n : ℕ) (hz : band b t x (x+p) n) :
    |log (Poi.mass (t^2) n) - log (cell t (loc b t n)) - cube b t x| ≤ slack p := by
  have he := H.local_size hz.1.le hz.2
  have h1 := central_index b H.std n he
  have hn : p ≤ n := by nlinarith [H.hp,H.scale]
  obtain ⟨h₂,h₃,h₄⟩ := H.powers hz.1.le hz.2
  refine (lattice_log b H.std n he x).trans ?_
  have hs : (1/t)/t ≤ 1/p := by
    refine (div_le_div_of_nonneg_right H.small H.std.le).trans ?_
    exact one_div_le_one_div_of_le H.pos H.scale
  rw [add_div _ (1/t),slack]
  have hp := H.pos
  simp only [div_eq_mul_inv] at *
  linarith [enveloped hn,show 0 < p⁻¹ by positivity]

theorem upper_exp (b : Bool) :
    prob b t (x+p) ≤ exp (-(x+p)^2/2 + cube b t x + slack p) := by
  have h := H.bounds
  refine (far b H.std h.2.2.2 h.2.2.1).trans (exp_le_exp.mpr ?_)
  obtain ⟨h1,_,h2⟩ := H.powers h.2.1 le_rfl
  have hc := (abs_le.mp (deviation b H.std (H.local_size h.2.1 le_rfl))).2
  have he := (abs_le.mp ((cube_diff b H.std x (x+p)).le.trans h2)).2
  unfold slack
  have := H.pos
  simp only [div_eq_mul_inv] at *
  linarith [envelope_nn p,show 0 < p⁻¹ by positivity]

lemma log_step : log (bar (x-1/t)) - log (bar x) ≤ slack p := by
  have ht := H.std
  have hp := H.pos
  refine (le_abs_self _).trans ((log_modulus _ _).trans ?_)
  rw [show x-1/t-x = -(1/t) by ring,abs_neg,abs_of_pos (by positivity : 0 < 1/t)]
  have hh : (1+|x|+1/t) ≤ 3*p^3 := by
    linarith [H.center,H.small,H.pow 3 (by decide),H.hp]
  calc
    _ ≤ 4*(3*p^3)*(1/t) := by gcongr
    _ = 12*(p^3/t) := by ring
    _ ≤ _ := by
      have h1 := H.mesh
      unfold slack
      simp only [div_eq_mul_inv] at *
      linarith [envelope_nn p,show 0 < p⁻¹ by positivity]

end ProductBr.Normal.Tube
