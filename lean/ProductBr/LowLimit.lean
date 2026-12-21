import ProductBr.HighLimit

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {β : ℝ} (G : Rate l (fun i => (S i).T) (fun i => (S i).M) β) (hb : 0 < β) (c : Label)
include H
include G hb

/-- The endpoint at zero uses only nonnegativity on its lower side. -/
theorem minimum :
    ProbLimit l (fun i => (S i).P) (fun i x => (S i).minimum c x / (density c*(S i).T))
      (lowRoot (β/density c)) := by
  have hr := density_pos c
  have hs := div_pos hb hr
  have ht := low_bounds hs
  apply ProbLimit.of_rare
  · intro x hx
    rcases lt_or_ge x 0 with h|h
    · refine impossible ?_
      filter_upwards [G.pos,H.nominal c] with i hi hp z
      exact not_le.mpr (h.trans_le (div_nonneg ((S i).minimum_nn c z hi) hp.le))
    obtain ⟨y,hy,h1⟩ := exists_between hx
    have hyp := h.trans_lt hy
    have hi := below_low hs hyp.le h1
    refine ((H.big_down c hyp (h1.trans ht.2.1)).upper_peak G ((div_lt_iff₀' hr).mp hi)).mono ?_
    filter_upwards [H.nominal c] with i hp z hz
    exact neg_lt.mp (((div_le_iff₀ hp).mp hz).trans_lt (mul_lt_mul_of_pos_right hy hp))
  intro x hx
  obtain ⟨y,hy,h1⟩ := exists_between (lt_min hx ht.2.1)
  have hi := above_low hs hy (h1.le.trans (min_le_right _ _))
  refine ((H.big_down c (ht.1.trans_lt hy) (h1.trans_le (min_le_right _ _))).lower_peak G
    ((lt_div_iff₀' hr).mp hi)).mono ?_
  filter_upwards [H.nominal c] with i hp z hz
  exact le_neg.mp ((mul_le_mul_of_nonneg_right
    (h1.le.trans (min_le_left _ _)) hp.le).trans ((le_div_iff₀ hp).mp hz))

end ProductBr.Regime
