import ProductBr.LargeScale

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Tilt

lemma quadratic : Profile (fun t => t^2/2) id := by
  refine ⟨fun t => ?_,strictMono_id,continuous_id⟩
  convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
  simp

lemma remainder {x : ℝ} (h : |x| ≤ 1) :
    |exp x - (1 + x + x^2/2)| ≤ |x|^3 := by
  have he := exp_bound h (show 0 < 3 by decide)
  norm_num [sum_range_succ,Nat.factorial] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

lemma normalize {B m : ℝ} (hp : 0 < B) (hm : 0 < m) (b : Bool) (t : ℝ) :
    m * jump b (√(B/m)) t ^ 2 / B = t^2 := by
  rw [jump,mul_pow,mul_pow,sign_square,sq_sqrt (by positivity)]
  field_simp

lemma shift_bound {B m : ℝ} (hp : 0 < B) (hm : 0 < m) (b : Bool) (t : ℝ)
    (h : |jump b (√(B/m)) t| ≤ 1) :
    |shift (poissonK m) b (√(B/m)) m t / B - t^2/2| ≤ |jump b (√(B/m)) t| * t^2 := by
  let x := jump b (√(B/m)) t
  have h1 : m*x^2/B = t^2 := normalize hp hm b t
  have he : shift (poissonK m) b (√(B/m)) m t / B - t^2/2 =
      m*(exp x-(1+x+x^2/2))/B := by
    rw [← h1,shift,poissonK]
    dsimp only [x]
    ring
  rw [he,abs_div,abs_of_pos hp,abs_mul,abs_of_pos hm]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (remainder h) hm.le) hp.le).trans ?_
  rw [← h1,pow_succ,sq_abs]
  exact le_of_eq (by dsimp only [x]; ring)

def medium (m B : ℝ) (b : Bool) (s : ℝ) := sign b * m + s*√(m*B)

lemma medium_identity {m B : ℝ} (hp : 0 < B) (hm : 0 < m) (b : Bool) (s : ℝ) :
    transform b (√(B/m)) m (medium m B b s) / B = s := by
  rw [transform,medium,add_sub_cancel_left,sqrt_div hp.le,sqrt_mul hm.le]
  field_simp
  rw [sq_sqrt hp.le,mul_comm]

variable {α : Type} {l : Filter α} {B m : α → ℝ} {s : ℝ}

theorem medium_aim (h : Tendsto B l atTop) (hm : ∀ᶠ i in l, 0 < m i)
    (hB : Tendsto (fun i => B i/m i) l (𝓝 0)) (b : Bool) (hs : 0 < s) :
    Aim l B m (fun i => medium (m i) (B i) b s) b (s^2/2) := by
  have ha := hB.sqrt
  rw [sqrt_zero] at ha
  refine ⟨fun i => √(B i/m i),m,0,s,(fun t => t^2/2),id,h,?_,ha,hs,quadratic,?_,?_,?_⟩
  · filter_upwards [h.eventually_gt_atTop 0,hm] with i hi hj
    positivity
  · simp only [id]; ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually_gt_atTop 0,hm] with i hi hj
    exact (medium_identity hi hj b s).symm
  intro t
  have he := ((ha.const_mul t).mul_const (sign b)).abs
  rw [mul_zero,zero_mul,abs_zero] at he
  have h1 := he.mul_const (t^2)
  rw [zero_mul] at h1
  apply (tendsto_iff_dist_tendsto_zero).mpr
  simp only [Real.dist_eq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
  · exact .of_forall fun _ => abs_nonneg _
  filter_upwards [h.eventually_gt_atTop 0,hm,he.eventually_le_const zero_lt_one] with i hi hj hk
  exact shift_bound hi hj b t hk

end ProductBr.Tilt
