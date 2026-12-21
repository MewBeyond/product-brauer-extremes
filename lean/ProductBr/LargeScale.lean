import ProductBr.LogTails

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Tilt

def drift (b : Bool) (rho t : ℝ) := rho*(exp (sign b*t)-1)
def slope (b : Bool) (rho t : ℝ) := rho*sign b*exp (sign b*t)

lemma strictly {rho : ℝ} (hr : 0 < rho) (b : Bool) :
    Profile (drift b rho) (slope b rho) := by
  constructor
  · intro t
    convert ((((hasDerivAt_id' t).const_mul (sign b)).exp).sub_const 1).const_mul rho using 1
    unfold slope; ring
  · intro x y h
    unfold slope
    cases b
    · simp only [sign,Bool.false_eq_true,if_false,neg_mul,one_mul]
      exact mul_lt_mul_of_neg_left (exp_lt_exp.mpr (neg_lt_neg h)) (by linarith)
    simp only [sign,if_true,mul_one,one_mul]
    exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr h) hr
  unfold slope; fun_prop

lemma at_root {c : ℝ} (hc : 0 < c) (b : Bool) :
    exp (sign b * (sign b * log c)) = c := by
  rw [← mul_assoc,← sq,sign_square,one_mul,exp_log hc]

def large (m : ℝ) (b : Bool) (c : ℝ) := sign b * (c*m)

variable {α : Type} {l : Filter α} {T : α → ℝ} {rho c : ℝ} {b : Bool}

/-- The same computation yields the cost on either side, including the
lower tail on which the target of the signed transform is negative. -/
theorem large_aim (ht : Tendsto T l atTop) (hr : 0 < rho)
    (hc : 0 < c) (h : 0 < sign b * log c) :
    Aim l T (fun i => rho*T i) (fun i => large (rho*T i) b c) b (rho*ProductBr.rate c) := by
  refine ⟨fun _ => 1,fun _ => 0,1,sign b * log c,drift b rho,slope b rho,ht,
    .of_forall (fun _ => zero_lt_one),tendsto_const_nhds,h,strictly hr b,?_,?_,?_⟩
  · rw [drift,slope,at_root hc,ProductBr.rate]
    simp only [sign]
    split <;> ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with i hi
    rw [slope,at_root hc,transform,large]
    field_simp
    ring
  intro t
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  rw [drift,shift,poissonK,jump,mul_one,mul_comm t]
  field_simp
  ring

end ProductBr.Tilt
