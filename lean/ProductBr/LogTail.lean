import ProductBr.Mills

noncomputable section
open Real Filter Topology
namespace ProductBr

/-- A two-sided version of the mean value identity. -/
lemma segment {f g : ℝ → ℝ} (hd : ∀ t : ℝ, HasDerivAt f (g t) t) (x y : ℝ) :
    ∃ t, (x ≤ t ∧ t ≤ y ∨ y ≤ t ∧ t ≤ x) ∧ f y - f x = g t * (y-x) := by
  have H : ∀ a b, a < b → ∃ t ∈ Set.Ioo a b, f b - f a = g t * (b-a) := by
    intro a b h
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g h
      (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
    exact ⟨t,ht,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp e).symm⟩
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨t,ht,e⟩ := H x y h
    exact ⟨_,Or.inl ⟨ht.1.le,ht.2.le⟩,e⟩
  · subst y; exact ⟨x,by simp⟩
  obtain ⟨t,ht,e⟩ := H y x h
  exact ⟨t,Or.inr ⟨ht.1.le,ht.2.le⟩,by linarith⟩

lemma segment_size {x y t : ℝ} (h : x ≤ t ∧ t ≤ y ∨ y ≤ t ∧ t ≤ x) :
    |t| ≤ |x|+|y-x| := by
  rcases h with ⟨_,_⟩|⟨_,_⟩ <;> rw [abs_le] <;>
    constructor <;> linarith [le_abs_self x,neg_le_abs x,le_abs_self (y-x),neg_le_abs (y-x)]

namespace Normal

lemma hazard (x : ℝ) : phi x / bar x ≤ 4*(1+|x|) := by
  rcases le_total x 1 with h|h
  · have h1 : phi x ≤ 2 * phi 1 := by
      rw [phi,phi,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ constant_pos.le
      have h2 : exp (1/2) ≤ 2 := by
        refine (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num : (1:ℝ)/2<1)).trans ?_
        norm_num
      calc
        _ ≤ exp (1/2) * exp (-(1:ℝ)^2/2) := by
          rw [← exp_add]
          apply exp_le_exp.mpr
          nlinarith [sq_nonneg x]
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    have h2 := (mills_lower (by norm_num : (0:ℝ) < 1)).trans (down h)
    rw [div_le_iff₀ (positive x)]
    rw [inv_one] at h2
    nlinarith [mul_nonneg (abs_nonneg x) (positive x).le]
  have hx := zero_lt_one.trans_le h
  have hl := (div_le_iff₀ (by positivity)).mp (mills_lower hx)
  rw [div_le_iff₀ (positive x),abs_of_pos hx]
  rw [mul_comm _ (bar x)]
  exact hl.trans (mul_le_mul_of_nonneg_left
    (by linarith [inv_le_one_of_one_le₀ h]) (positive x).le)

theorem log_modulus (x y : ℝ) :
    |log (bar y) - log (bar x)| ≤ 4*(1+|x|+|y-x|)*|y-x| := by
  obtain ⟨t,ht,he⟩ := segment (fun a => (bar_deriv a).log (positive a).ne') x y
  rw [he,abs_mul,neg_div,abs_neg,abs_of_pos (div_pos (phi_pos _) (positive _))]
  exact mul_le_mul_of_nonneg_right ((hazard t).trans (by linarith [segment_size ht]))
    (abs_nonneg _)

end Normal

end ProductBr
