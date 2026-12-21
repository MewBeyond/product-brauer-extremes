import ProductBr.LargeRun

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {β : ℝ} (G : Rate l (fun i => (S i).T) (fun i => (S i).M) β) (hb : 0 < β) (c : Label)
include H
include G hb

theorem maximum :
    ProbLimit l (fun i => (S i).P) (fun i x => (S i).maximum c x / (density c*(S i).T))
      (highRoot (β/density c)) := by
  have hr := density_pos c
  have ht := high_spec (div_pos hb hr)
  apply ProbLimit.of_rare
  · intro x hx
    obtain ⟨y,hy,h1⟩ := exists_between (max_lt hx ht.1)
    have hy1 := (le_max_right _ _).trans_lt hy
    have hi := (rising hy1.le h1).trans_eq ht.2
    refine ((H.big_up c hy1).lower_peak G ((lt_div_iff₀' hr).mp hi)).mono ?_
    filter_upwards [H.nominal c] with i hp z hz
    exact ((div_le_iff₀ hp).mp hz).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hy.le) hp.le)
  intro x hx
  obtain ⟨y,hy,h1⟩ := exists_between hx
  have hi := ht.2.symm.trans_lt (rising ht.1.le hy)
  refine ((H.big_up c (ht.1.trans hy)).upper_peak G ((div_lt_iff₀' hr).mp hi)).mono ?_
  filter_upwards [H.nominal c] with i hp z hz
  exact (mul_lt_mul_of_pos_right h1 hp).trans_le ((le_div_iff₀ hp).mp hz)

end ProductBr.Regime
