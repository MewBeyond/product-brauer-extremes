import ProductBr.Extrema

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr.Run

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F}
  {B z : α → ℝ} {c : Label} {b : Bool} {w : ℝ} (H : Run l S B c b z w)
include H
variable {β : ℝ} (G : Rate l B (fun i => (S i).M) β)
include G

theorem upper_peak (ha : β < w) :
    Rare l (fun i => (S i).P) (fun i x => z i < (S i).peak c b x) := by
  refine (H.absent G ha).mono ?_
  filter_upwards [G.pos] with i hi x hx
  exact ((S i).peak_hit c b x hi _).mpr hx

theorem lower_peak (ha : w < β) :
    Rare l (fun i => (S i).P) (fun i x => (S i).peak c b x ≤ z i) := by
  refine (H.present G ha).mono ?_
  filter_upwards [G.pos] with i hi x hx hh
  exact (not_lt.mpr hx) (((S i).peak_hit c b x hi _).mp hh)

end ProductBr.Run
