import ProductBr.Normal

noncomputable section
open Real Filter Topology
namespace ProductBr.Normal

lemma below_limit {f g : ℝ → ℝ} (hd : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hn : ∀ t, 0 < t → 0 ≤ g t) (hl : Tendsto f atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) : f x ≤ 0 := by
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop x] with y hy
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g hy
    (fun a ha => (hd a (hx.trans_le ha.1)).continuousAt.continuousWithinAt)
    (fun a ha => hd a (hx.trans ha.1))
  exact sub_nonneg.mp ((le_div_iff₀ (sub_pos.mpr hy)).mp
    ((hn t (hx.trans ht.1)).trans_eq e) |>.trans' (by simp))

theorem mills_upper {x : ℝ} (hx : 0 < x) : bar x ≤ phi x / x := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun u => bar u - phi u/u) (phi t/t^2) t := by
    intro t ht
    convert (bar_deriv t).sub ((phi_deriv t).div (hasDerivAt_id' t) ht.ne') using 1
    field_simp
    ring
  have hl : Tendsto (fun u => bar u - phi u/u) atTop (𝓝 0) :=
    by simpa using bar_limit.sub (phi_limit.div_atTop tendsto_id)
  exact sub_nonpos.mp (below_limit hd (fun t _ => div_nonneg (phi_pos t).le (sq_nonneg _)) hl hx)

theorem mills_lower {x : ℝ} (hx : 0 < x) : phi x / (x+x⁻¹) ≤ bar x := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun u => phi u/(u+u⁻¹)-bar u)
      (2*phi t / (t^2+1)^2) t := by
    intro t ht
    have hg : HasDerivAt (fun u : ℝ => u + u⁻¹) (1 + -(1:ℝ)/t^2) t := by
      convert (hasDerivAt_id' t).add ((hasDerivAt_id' t).inv ht.ne') using 1
    convert ((phi_deriv t).div hg (by dsimp; positivity)).sub (bar_deriv t) using 1
    field_simp
    ring
  have ht : Tendsto (fun u : ℝ => u + u⁻¹) atTop atTop :=
    tendsto_id.atTop_add tendsto_inv_atTop_zero
  have hl : Tendsto (fun u => phi u/(u+u⁻¹)-bar u) atTop (𝓝 0) :=
    by simpa using (phi_limit.div_atTop ht).sub bar_limit
  exact sub_nonpos.mp (below_limit hd
    (fun t _ => div_nonneg (mul_nonneg (by norm_num) (phi_pos t).le) (sq_nonneg _)) hl hx)

theorem positive (x : ℝ) : 0 < bar x := by
  let t := max x 1
  have ht : 0 < t := zero_lt_one.trans_le (le_max_right _ _)
  exact (div_pos (phi_pos t) (by positivity)).trans_le
    ((mills_lower ht).trans (down (le_max_left _ _)))

end ProductBr.Normal
