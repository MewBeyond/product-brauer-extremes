import ProductBr.FastTrack
import ProductBr.LogTails

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr.Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {B z : α → ℝ} {rho w : ℝ} {b : Bool}
  (R : Fast.Track l (fun i => (S i).Q) B)
  (A : Tilt.Aim l B (fun i => rho*(S i).T) z b w)
include H R A

theorem log_columns {κ : Type} [Fintype κ] [DecidableEq κ]
    (hr : 1/2 ≤ rho ∧ rho ≤ 1) (D : ∀ i, Columns κ (S i).E rho) :
    Rate l B (fun i => (S i).P.pr (fun x => ∀ j, z i < sign b * (S i).values (D i) x j))
      (Fintype.card κ * (-w)) := by
  let k := Fintype.card κ
  obtain ⟨C,hc,_,hk,geo⟩ := H.budget k
  let u := fun i => depth (B i)
  let δ := fun i => radius d F C (u i)
  have hh := ((R.ready.valid F hc).and geo).mono fun i hi =>
    (S i).sandwich (D i) hi.1 hi.2 (by omega) (by dsimp [k]; omega) hk hr (fun _ => b)
      (fun _ => z i)
  have h₁ := A.poisson (y:=fun i => z i+δ i) (R.mean_pos F hc hr) (R.close_mean F hc hr)
    (by simpa only [add_sub_cancel_left] using R.radius_rate C d F)
  have h₂ := A.poisson (y:=fun i => z i-δ i) (R.mean_pos F hc hr) (R.close_mean F hc hr)
    (by simpa only [sub_right_comm (z _) _ (z _),sub_self,zero_sub,neg_div,neg_zero]
      using (R.radius_rate C d F).neg)
  have hf := h₁.pow k
  have hg := h₂.pow k
  simp only [prod_const,card_univ] at hh
  exact Rate.sandwich R.speed hf hg (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)
    (R.ready.payment_small (R.rare hf) d k (by positivity) hc)
    (R.ready.payment_small (R.rare hg) d k (by positivity) hc)

end ProductBr.Regime
