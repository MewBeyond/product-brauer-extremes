import ProductBr.BothLimits

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable (hm : Tendsto (fun i => (S i).M) l atTop)
  (hl : Tendsto (fun i => log (S i).M / (S i).T) l (𝓝 0)) (c : Label) (b : Bool)
include H hm hl

theorem mid {s : ℝ} (hs : 0 < s) :
    Run l S (fun i => log (S i).M) c b
      (fun i => Tilt.medium (density c*(S i).T) (log (S i).M) b s) (s^2/2) := by
  have h1 := tendsto_log_atTop.comp hm
  have h2 := negligible (H.index.eventually_gt_atTop 0) hl
  refine ⟨H,⟨H.grow,h1,h2⟩,Tilt.medium_aim h1 (H.nominal c) ?_ b hs⟩
  simpa only [div_mul_eq_div_div_swap,zero_div] using hl.div_const (density c)

theorem intermediate_abundance {s : ℝ} (hs : 0 < s) :
    ProbLimit l (fun i => (S i).P) (fun i x => log (1+(S i).hits c b
      (Tilt.medium (density c*(S i).T) (log (S i).M) b s) x) / log (S i).M)
      (max (1-s^2/2) 0) :=
  (H.mid hm hl c b hs).abundance (Rate.power hm)

/-- The leading signed extremum normalized by the square root of m log M. -/
theorem leading :
    ProbLimit l (fun i => (S i).P) (fun i x =>
      ((S i).peak c b x - sign b*(density c*(S i).T)) /
        √((density c*(S i).T)*log (S i).M)) (√2) := by
  have Hs : ∀ᶠ i in l, 0 < √((density c*(S i).T)*log (S i).M) := by
    filter_upwards [H.nominal c,hm.eventually_gt_atTop 1] with i h1 h2
    exact sqrt_pos.mpr (mul_pos h1 (log_pos h2))
  have he := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  apply ProbLimit.of_rare
  · intro y hy
    obtain ⟨s,h1,h2⟩ := exists_between (max_lt hy (by positivity : (0:ℝ)<√2))
    have h0 := (le_max_right _ _).trans_lt h1
    have ht : s^2/2 < 1 := by nlinarith
    refine ((H.mid hm hl c b h0).lower_peak (Rate.power hm) ht).mono ?_
    filter_upwards [Hs] with i hi x hx
    rw [Tilt.medium]
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ hi).mp
      (hx.trans ((le_max_left _ _).trans h1.le)))
  intro y hy
  obtain ⟨s,h1,h2⟩ := exists_between hy
  have h0 := lt_trans (by positivity) h1
  have ht : 1 < s^2/2 := by nlinarith [sqrt_nonneg (2:ℝ)]
  refine ((H.mid hm hl c b h0).upper_peak (Rate.power hm) ht).mono ?_
  filter_upwards [Hs] with i hi x hx
  rw [Tilt.medium]
  exact (lt_sub_iff_add_lt').mp ((lt_div_iff₀ hi).mp (h2.trans_le hx))

theorem intermediate :
    ProbLimit l (fun i => (S i).P) (fun i x =>
      ((S i).peak c b x - sign b*(density c*(S i).T)) /
        √(2*(density c*(S i).T)*log (S i).M)) 1 := by
  intro ε he
  refine (H.leading hm hl c b (ε*√2) (by positivity)).mono (.of_forall ?_)
  intro i x hx
  have hp : 0 < √(2:ℝ) := by positivity
  dsimp only at hx
  rw [mul_assoc,sqrt_mul (by norm_num),div_mul_eq_div_div_swap,
    div_sub_one hp.ne',abs_div,abs_of_pos hp,le_div_iff₀ hp] at hx
  exact hx

end ProductBr.Regime
