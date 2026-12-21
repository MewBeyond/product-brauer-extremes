import ProductBr.Gumbel

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Normal

def cdf (x : ℝ) := 1-bar x

theorem continuous_cdf : Continuous cdf :=
  continuous_const.sub (continuous_iff_continuousAt.mpr fun x => (bar_deriv x).continuousAt)

lemma symmetry (x : ℝ) : bar (-x) = cdf x := by
  have hd : ∀ t, HasDerivAt (fun u => bar (-u)+bar u) 0 t := by
    intro t
    have h := ((bar_deriv (-t)).comp t (hasDerivAt_id' t).neg).add (bar_deriv t)
    simpa only [Function.comp_def,phi,neg_sq,neg_mul,mul_neg,mul_one,neg_neg,add_neg_cancel]
      using h
  obtain ⟨_,_,he⟩ := segment hd 0 x
  rw [neg_zero,bar_zero,zero_mul] at he
  unfold cdf; linarith

def side (x : ℝ) : Bool := decide (0 ≤ x)
def half (x y : ℝ) : Prop := if 0 ≤ x then y ≤ x else y < x
def endpoint (x : ℝ) (b : Bool) := if b then bar |x| else 1
def coef (x : ℝ) (b : Bool) : ℝ := if 0 ≤ x then if b then -1 else 1 else if b then 1 else 0

lemma project (x : ℝ) : (∑ b, coef x b * endpoint x b) = cdf x := by
  by_cases hx : 0 ≤ x
  · simp [coef,endpoint,hx,cdf,abs_of_nonneg hx]
    ring
  simp [coef,endpoint,hx,abs_of_neg (lt_of_not_ge hx),symmetry]

lemma interval_bit (x y : ℝ) :
    bit (half x y) = ∑ b : Bool, coef x b * bit (b=true → |x| < sign (side x)*y) := by
  by_cases hx : 0 ≤ x
  · simp [half,coef,hx,side,sign,abs_of_nonneg hx]
    rw [← not_lt,bit_not]; ring
  simp [half,coef,hx,side,sign,abs_of_neg (lt_of_not_ge hx)]

end ProductBr.Normal
