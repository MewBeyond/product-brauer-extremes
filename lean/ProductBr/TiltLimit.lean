import ProductBr.TiltSides

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Tilt

variable {α : Type} {l : Filter α} {B x p : α → ℝ} {M : α → ℝ → ℝ}
  {φ D : ℝ → ℝ} {s : ℝ}
variable (H : System l B x p M φ D s)
include H

lemma System.pos : ∀ᶠ i in l, 0 < p i := by
  have h := H.mid (show s < s+1 by linarith) (show s+1 < s+2 by linarith)
  filter_upwards [h,(H.asymp (s+1)).pos] with i hi hj
  exact pos_of_mul_pos_right ((half_pos hj).trans_le hi) (exp_pos _).le

lemma System.upper {a : ℝ} (h : φ s - s*D s < a) :
    ∀ᶠ i in l, log (p i)/B i < a := by
  have he := ((H.asymp s).lim.sub (H.target.const_mul s)).eventually_lt_const h
  filter_upwards [he,H.costs,H.pos,H.grow.eventually_gt_atTop 0] with i hi hc hp hb
  refine lt_of_le_of_lt ?_ hi
  rw [← mul_div_assoc,← sub_div,div_le_div_iff_of_pos_right hb,le_sub_iff_add_le',← log_exp (s*x i),
    ← log_mul (exp_pos _).ne' hp.ne']
  exact log_le_log (mul_pos (exp_pos _) hp) (hc.upper s H.active)

lemma System.lower {a : ℝ} (h : a < φ s - s*D s) :
    ∀ᶠ i in l, a < log (p i)/B i := by
  obtain ⟨t,u,ht,hu,h0⟩ := H.profile.approach h
  have h1 := (((H.asymp t).lim.sub
    (tendsto_const_nhds (x:=log 2) |>.div_atTop H.grow)).sub_const (t*D u))
  rw [sub_zero] at h1
  filter_upwards [h1.eventually (lt_mem_nhds h0),H.mid ht hu,H.pos,(H.asymp t).pos,
    H.grow.eventually_gt_atTop 0] with i hi hm hp ht' hb
  have hlog := log_le_log (half_pos ht') hm
  rw [log_div ht'.ne' two_ne_zero,log_mul (exp_pos _).ne' hp.ne',log_exp] at hlog
  refine lt_of_lt_of_le hi ?_
  rw [← sub_div,sub_le_iff_le_add',div_le_iff₀ hb,add_mul,div_mul_cancel₀ _ hb.ne']
  simpa only [mul_assoc] using hlog

/-- A logarithmic estimate from finite Laplace sums; the same proof handles
both large deviations and a shrinking tilting parameter. -/
theorem System.rate : Rate l B p (φ s - s*D s) :=
  ⟨H.pos,tendsto_order.mpr ⟨fun _ => H.lower,fun _ => H.upper⟩⟩

end ProductBr.Tilt
