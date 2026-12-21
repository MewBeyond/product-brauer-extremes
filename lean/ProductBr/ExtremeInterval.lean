import ProductBr.JointGaussian

noncomputable section
open Real Finset Filter Topology ProductBr.Extreme
namespace ProductBr

namespace Study

variable {d F : ℕ} (S : Study d F)

lemma band_extrema (c : Label) (m : ℝ) (t : Bool → ℝ → ℝ) (z : Bool → ℝ)
    (h : 0 < S.M) (x : S.sample) :
    S.band c m t z x ↔
      m-√m*t false (z false) ≤ S.minimum c x ∧
      S.minimum c x ≤ S.maximum c x ∧ S.maximum c x ≤ m+√m*t true (z true) := by
  constructor
  · intro hx
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := S.extremes c x h
    exact ⟨(hx j).1.trans_eq hj.symm,(S.extrema_bounds c x i).1.trans_eq hi.symm,
      hi.trans_le (hx i).2⟩
  rintro ⟨hl,_,hu⟩ e
  exact ⟨hl.trans (S.extrema_bounds c x e).1,(S.extrema_bounds c x e).2.trans hu⟩

end Study

namespace Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {rho : ℝ} {t : α → Bool → ℝ → ℝ} {a : Bool → ℝ}
  (U : Calibration l (fun i => (S i).M) (fun i => (S i).T) rho t a)
  {κ : Type} [Fintype κ] [DecidableEq κ]
include H U

theorem gumbel_window (c : Label) (hc : density c = rho) (z : Bool → ℝ) :
    Tendsto (fun i => (S i).P.pr (fun x =>
      rho*(S i).T - √(rho*(S i).T)*t i false (z false) ≤ (S i).minimum c x ∧
      (S i).minimum c x ≤ (S i).maximum c x ∧ (S i).maximum c x ≤
        rho*(S i).T + √(rho*(S i).T)*t i true (z true))) l
      (𝓝 (exp (-(a true * exp (-z true)) - a false * exp (-z false)))) := by
  refine (H.gumbel U c hc z).congr' ?_
  filter_upwards [U.size.eventually_gt_atTop 0] with i hi
  exact (S i).P.pr_cong ((S i).band_extrema c _ _ _ hi)

end Regime

end ProductBr
