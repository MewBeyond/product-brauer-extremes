import ProductBr.AbundanceUpper

noncomputable section
open Real Filter Topology
namespace ProductBr.Run

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F}
  {B z : α → ℝ} {c : Label} {b : Bool} {w : ℝ} (H : Run l S B c b z w)
include H
variable {β : ℝ} (G : Rate l B (fun i => (S i).M) β)
include G

theorem many {a : ℝ} (ha : 0 ≤ a) (hab : a < β-w) :
    Rare l (fun i => (S i).P) (fun i x => (S i).hits c b (z i) x ≤ exp (a*B i)) := by
  obtain ⟨δ,hδ,hd⟩ := exists_between (show 0 < (β-w-a)/5 by linarith)
  have hK := G.mul (Rate.lin_exp H.speed (-4*δ))
  have hL := Rate.lin_exp H.speed (-w-δ)
  have hJ := Rate.lin_exp H.speed (-2*w+δ)
  have hKL := hK.mul hL
  have htop := hKL.huge H.speed (by linarith)
  have h1 := (tendsto_const_nhds (x:=(8:ℝ))).div_atTop htop
  have h2 := (Fast.exempt H.speed d).const_mul 2
  have h3 := (((Rate.const H.speed (a:=8) (by norm_num)).mul hK).mul hJ).less
    (G.mul (hL.pow 2)) H.speed (by push_cast; linarith)
  have h4 := (h1.add h2).add h3
  rw [mul_zero,add_zero,add_zero] at h4
  have h5 := (Rate.lin_exp H.speed a).less
    (hKL.div (Rate.const H.speed (a:=4) (by norm_num))) H.speed (by linarith)
  refine rare_of_bound h4 ?_
  have h6 := negligible (hKL.div (Rate.const H.speed (a:=4) (by norm_num))).pos h5
  filter_upwards [H.uniform hδ,h6,hK.pos,G.pos,H.speed.eventually_gt_atTop 0] with i hi he hk hm hb
  have hkm := mul_le_of_le_one_right hm.le (exp_le_one_iff.mpr
    (show -4*δ*B i ≤ 0 by nlinarith))
  refine le_trans ?_ (hi.graph (exp_pos _) (exp_pos _).le
    (by unfold Fast.exception; positivity) hk hkm)
  exact (S i).P.pr_mono fun _ h => h.trans he

theorem present (ha : w < β) :
    Rare l (fun i => (S i).P) (fun i x => ¬0 < (S i).hits c b (z i) x) :=
  (H.many G (le_refl 0) (sub_pos.mpr ha)).mono
    (.of_forall fun _ _ h => (not_lt.mp h).trans (exp_pos _).le)

end ProductBr.Run
