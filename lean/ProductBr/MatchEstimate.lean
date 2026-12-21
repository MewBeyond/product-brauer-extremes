import ProductBr.MatchCost

noncomputable section
open Real
namespace ProductBr.Poi

def constant (k C : ℝ) := k^2 * exp k + k*C + k*(k+1)*(C+1) + 2*k

variable {k C v r q s : ℝ}

lemma constant_nn (hk : 0 ≤ k) (hC : 0 ≤ C) : 0 ≤ constant k C := by
  unfold constant; positivity

lemma small_exp {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ k) :
    exp t ≤ 1+t+t^2*exp k := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  have h' : exp t ≤ 1+t*exp t := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h' ht,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) (sq_nonneg t)]

lemma residue (hk : 0 ≤ k) (hC : 0 ≤ C) (hq : 0 < q)
    (hr : 0 ≤ r) (h : r ≤ 1/q) (hv : 1 ≤ v) (hvq : v ≤ q) :
    exp (k*r*(v-1)) - (1 - k*(r+C/q^2) + k*((r-(k+1)*(C+1)/q^2)*v)) ≤
      constant k C * v^2 / q^2 := by
  have hv' : 0 ≤ v := zero_le_one.trans hv
  have ht : 0 ≤ k*r*(v-1) := by have := sub_nonneg.mpr hv; positivity
  have h1 : k*r*(v-1) ≤ k*v/q := by
    rw [show k*v/q = k*(1/q)*v by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h hk) (by linarith) (by linarith) (by positivity)
  have h2 : k*v/q ≤ k := (div_le_iff₀ hq).mpr (mul_le_mul_of_nonneg_left hvq hk)
  refine (sub_le_sub (small_exp ht (h1.trans h2)) le_rfl).trans ?_
  have ha := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h1 2) (exp_pos k).le
  have hb : k*C/q^2 ≤ k*C * v^2/q^2 := by
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by nlinarith)) (by positivity)
  have hh : k*(k+1)*(C+1)*v/q^2 ≤ k*(k+1)*(C+1)*v^2/q^2 := by
    gcongr
    nlinarith
  have hz : 0 ≤ 2*k*v^2/q^2 := by positivity
  rw [div_pow] at ha
  simp only [div_eq_mul_inv,constant] at *
  linarith only [ha,hb,hh,hz]

lemma cheap (hk : 0 ≤ k) (hk' : k = 0 ∨ 1 ≤ k) (hC : 0 ≤ C) (hq : 1 ≤ q) (h : r ≤ 1/q)
    (hs : 0 ≤ s) (hvq : q ≤ exp s) :
    s*k + k*r*(exp s-1) ≤ constant k C * exp (s*(k+2)) / q^2 := by
  have hv := one_le_exp hs
  have hp : 0 < q := by linarith
  have hr' := h.trans (one_div_le_one_div_of_le zero_lt_one hq)
  have ht : s*k + k*r*(exp s-1) ≤ 2*k*exp s := by
    have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp s) hk
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' hk)
      (sub_nonneg.mpr hv)
    linarith
  by_cases h1 : 1 ≤ k
  · refine ht.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    rw [mul_assoc (2*k), mul_add,exp_add,mul_two,exp_add,← sq]
    have hc : 2*k ≤ constant k C := le_add_of_nonneg_left (by positivity)
    exact mul_le_mul hc (mul_le_mul
      (exp_le_exp.mpr (le_mul_of_one_le_right hs h1))
      (pow_le_pow_left₀ hp.le hvq _) (sq_nonneg _) (exp_pos _).le)
      (by positivity) (constant_nn hk hC)
  rw [hk'.resolve_right h1]
  simp [constant]

theorem cost_bound {κ : Type} [Fintype κ] [DecidableEq κ] {P : Law (Finset κ)}
    (N : ℕ) (h : Pattern P q r C) (hs : 0 ≤ s) :
    vectorCost N P h.main s ≤
      exp (constant (Fintype.card κ) C * exp (s * (Fintype.card κ + 2)) / q^2) := by
  let k : ℝ := Fintype.card κ
  have hk : 0 ≤ k := Nat.cast_nonneg _
  by_cases hq : exp s ≤ q
  · refine (weighted_gap N P h.main hs).trans ?_
    have he := sub_le_sub le_rfl (match_value N h s) |>.trans
      (residue hk h.err (zero_lt_one.trans_le h.size) h.main h.freq (one_le_exp hs) hq)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (exp_pos _).le)).trans ?_
    refine le_trans ?_ (add_one_le_exp _)
    rw [mul_add,exp_add,mul_two,exp_add]
    exact le_of_eq (by ring)
  have hk' : k = 0 ∨ 1 ≤ k := by
    unfold k
    exact_mod_cast (show Fintype.card κ = 0 ∨ 1 ≤ Fintype.card κ by omega)
  exact (coarse_cost N P h.main hs).trans
    (exp_le_exp.mpr (cheap hk hk' h.err h.size h.freq hs (le_of_not_ge hq)))

end ProductBr.Poi
