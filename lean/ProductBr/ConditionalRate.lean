import ProductBr.Run

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr.Run

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F}
  {B z : α → ℝ} {c : Label} {b : Bool} {w : ℝ} (H : Run l S B c b z w)
include H
variable {C : ℝ} (e : ∀ i, (S i).E) (v : ∀ i, (S i).V) (y : ∀ i, (S i).Ω (v i))
  (hv : ∀ i, v i ∈ (S i).graph.ends (e i))

lemma center_mean (hg : ∀ i, (S i).goodCenter c (e i) (v i) (y i) C (B i)) :
    Tendsto (fun i => (Tilt.expected ((S i).coin c (e i) (v i) (y i) C (depth (B i))) -
      density c*(S i).T) / B i) l (𝓝 0) := by
  refine squeeze_zero (tiny H.speed) ?_
  filter_upwards [H.speed.eventually_gt_atTop 0] with i hi
  rw [abs_div,abs_of_pos hi]
  exact div_le_div_of_nonneg_right (hg i) hi.le

include hv

theorem fixed {h : ℕ} (hc : 1 ≤ C) (hk : 4*(d:ℝ) ≤ C)
    (geo : ∀ᶠ i in l, (S i).Level h C) (hn : 2 ≤ h)
    (hg : ∀ i, (S i).goodCenter c (e i) (v i) (y i) C (B i)) :
    Rate l B (fun i => (S i).pinned c (e i) (v i) (y i) b (z i)) (-w) := by
  let L := fun i => loss d F C (depth (B i))
  let D := fun i => (S i).coin c (e i) (v i) (y i) C (depth (B i))
  have hr := H.center_mean e v y hg
  have hs : ∀ᶠ i in l, Tilt.squares (D i) ≤ 32*(d:ℝ)^2 :=
    .of_forall fun i => (S i).squares_bound c (e i) (v i) (y i) (hv i)
  have hl := H.test.bernoulli (y:=fun i => z i + L i) D hr hs
    (by simpa only [add_sub_cancel_left] using H.time.loss_rate C d F)
  have hu := H.test.bernoulli (y:=fun i => z i - L i) D hr hs
    (by simpa only [sub_right_comm (z _) _ (z _),sub_self,zero_sub,neg_div,neg_zero]
      using (H.time.loss_rate C d F).neg)
  have ht := ((H.time.ready.valid F hc).and geo).mono (fun i hi =>
    (S i).fixed_limits c (e i) (v i) (y i) (hv i) hi.1 hi.2 hn hk b (z i))
  exact Rate.sandwich H.speed hl hu (ht.mono fun _ hi => hi.1) (ht.mono fun _ hi => hi.2)
    (H.time.ready.fixed_small (H.time.rare hl) d hc)
    (H.time.ready.fixed_small (H.time.rare hu) d hc)

theorem rarely {h : ℕ} (hc : 1 ≤ C)
    (geo : ∀ᶠ i in l, (S i).Level h C) (hn : 1 ≤ h) :
    ∀ᶠ i in l, ((S i).U (v i)).pr (fun x => ¬(S i).goodCenter c (e i) (v i) x C (B i))
      ≤ exception d (B i) := by
  have hw := H.time.ready.valid F hc
  have h1 := H.time.bias (rho:=density c)
    (μ:=fun i => (S i).middle c (e i) (v i) C (depth (B i))) hc
    (A:=40*(d:ℝ)^2+omitTo F C+12)
    (hw.mono fun i hi => (S i).middle_bound c (e i) (v i) hi)
  filter_upwards [hw,geo,H.time.residual_tiny C,tol_bound h1] with i hi hj he hb
  exact (S i).rare_center c (e i) (v i) (hv i) hi hj hn he hb

end ProductBr.Run
