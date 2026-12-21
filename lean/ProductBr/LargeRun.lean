import ProductBr.PeakEvent
import ProductBr.Branches

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {β : ℝ} (G : Rate l (fun i => (S i).T) (fun i => (S i).M) β) (hb : 0 < β) (c : Label)
include H

omit H in
lemma density_pos (c : Label) : 0 < density c :=
  lt_of_lt_of_le (by norm_num) (density_range c).1

lemma nominal : ∀ᶠ i in l, 0 < density c*(S i).T :=
  (H.index.eventually_gt_atTop 0).mono fun _ h => mul_pos (density_pos c) h

theorem big {x : ℝ} {b : Bool} (hx : 0 < x) (h : 0 < sign b*log x) :
    Run l S (fun i => (S i).T) c b
      (fun i => Tilt.large (density c*(S i).T) b x) (density c*rate x) :=
  ⟨H,⟨H.grow,H.index,.of_forall fun _ => le_rfl⟩,
    Tilt.large_aim H.index (density_pos c) hx h⟩

theorem big_up {x : ℝ} (hx : 1 < x) :
    Run l S (fun i => (S i).T) c true
      (fun i => x*(density c*(S i).T)) (density c*rate x) := by
  simpa only [Tilt.large,show sign true = 1 by rfl,one_mul] using
    H.big c (zero_lt_one.trans hx) (by simpa [sign] using log_pos hx : 0 < sign true*log x)

theorem big_down {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    Run l S (fun i => (S i).T) c false
      (fun i => -(x*(density c*(S i).T))) (density c*rate x) := by
  simpa only [Tilt.large,show sign false = -1 by rfl,neg_one_mul] using
    H.big c hx (by simpa [sign] using log_neg hx h1 : 0 < sign false*log x)

include G

theorem large_abundance {x : ℝ} {b : Bool} (hx : 0 < x) (h : 0 < sign b*log x) :
    ProbLimit l (fun i => (S i).P) (fun i y => log (1+(S i).hits c b
      (Tilt.large (density c*(S i).T) b x) y) / (S i).T) (max (β-density c*rate x) 0) :=
  (H.big c hx h).abundance G

end ProductBr.Regime
