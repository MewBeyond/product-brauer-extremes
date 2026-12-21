import ProductBr.AbundanceLower
import ProductBr.TwoSides

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr.Run

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F}
  {B z : α → ℝ} {c : Label} {b : Bool} {w : ℝ} (H : Run l S B c b z w)
include H
variable {β : ℝ} (G : Rate l B (fun i => (S i).M) β)
include G

theorem abundance :
    ProbLimit l (fun i => (S i).P)
      (fun i x => log (1+(S i).hits c b (z i) x) / B i) (max (β-w) 0) := by
  apply ProbLimit.of_rare
  · intro y hy
    rcases le_or_gt 0 y with h|h
    · have hw : y < β-w := (lt_max_iff.mp hy).resolve_right h.not_gt
      refine (H.many G h hw).mono ?_
      filter_upwards [H.speed.eventually_gt_atTop 0] with i hi x hx
      have hn := (S i).hits_nn c b (z i) x
      have he := (log_le_iff_le_exp (by positivity)).mp ((div_le_iff₀ hi).mp hx)
      exact le_trans (le_add_of_nonneg_of_le zero_le_one le_rfl) he
    refine impossible ?_
    filter_upwards [H.speed.eventually_gt_atTop 0] with i hi x
    exact not_le.mpr (h.trans_le (div_nonneg
      (log_nonneg (by linarith [(S i).hits_nn c b (z i) x])) hi.le))
  intro y hy
  obtain ⟨a,ha,h1⟩ := exists_between hy
  have hs := Rate.lin_exp H.speed a
  have h3 := (Rate.const H.speed (a:=2) two_pos).mul hs
  have h4 := h3.less (Rate.lin_exp H.speed y) H.speed (by linarith)
  refine (H.few G ((le_max_left _ _).trans_lt ha)).mono ?_
  filter_upwards [H.speed.eventually_gt_atTop 0,
    negligible (Rate.lin_exp H.speed y).pos h4] with i hi ht x hx
  have he := (le_div_iff₀ hi).mp hx
  have hn := (S i).hits_nn c b (z i) x
  have hr := (le_log_iff_exp_le (by positivity)).mp he
  have hz : 1 ≤ exp (a*B i) :=
    one_le_exp (mul_nonneg (le_max_right _ _ |>.trans ha.le) hi.le)
  linarith

end ProductBr.Run
