import ProductBr.PaymentBound

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr.Moderate

def mesh (t : ℝ) := exp ((log t - log (log t))/3)
def depth (t : ℝ) := ⌈mesh t⌉₊
def width (t : ℝ) := √t / mesh t
def pad (t : ℝ) := exp ((3/50)*log t)

lemma mesh_pos (t : ℝ) : 0 < mesh t := exp_pos _
lemma width_pos {t : ℝ} (ht : 0 < t) : 0 < width t := div_pos (sqrt_pos.mpr ht) (mesh_pos _)

lemma mesh_cube {t : ℝ} (ht : 1 < t) : mesh t ^ 3 = t / log t := by
  rw [mesh, ← exp_nat_mul,show (↑(3:ℕ):ℝ)*((log t-log (log t))/3) = log t-log (log t) by
    push_cast; ring,exp_sub,exp_log (by linarith),exp_log (log_pos ht)]

lemma width_sq {t : ℝ} (ht : 1 < t) : width t ^ 2 = mesh t * log t := by
  rw [width,div_pow,sq_sqrt (by linarith),div_eq_iff (pow_ne_zero 2 (mesh_pos t).ne')]
  calc
    t = mesh t ^ 3 * log t := by rw [mesh_cube ht,div_mul_cancel₀ _ (log_pos ht).ne']
    _ = _ := by ring

variable {α : Type} {l : Filter α} {T r x y : α → ℝ} {rho : ℝ}
variable (ht : Tendsto T l atTop)
include ht

lemma mesh_rate : Rate l (fun i => log (T i)) (fun i => mesh (T i)) (1/3) := by
  have h := ((Rate.power ht).lim.sub (Rate.logarithm ht).lim).div_const 3
  rw [sub_zero] at h
  apply Rate.exponential
  exact h.congr (fun i => by rw [← sub_div,div_right_comm])

lemma width_rate : Rate l (fun i => log (T i)) (fun i => width (T i)) (1/6) := by
  convert (Rate.power ht).root.div (mesh_rate ht) using 1
  norm_num

lemma depth_rate : Rate l (fun i => log (T i)) (fun i => (depth (T i):ℝ)) (1/3) :=
  (mesh_rate ht).ceil (tendsto_log_atTop.comp ht) (by norm_num)

lemma pad_rate : Rate l (fun i => log (T i)) (fun i => pad (T i)) (3/50) :=
  Rate.lin_exp (tendsto_log_atTop.comp ht) _

lemma mesh_top : Tendsto (fun i => mesh (T i)) l atTop :=
  (mesh_rate ht).huge (tendsto_log_atTop.comp ht) (by norm_num)

lemma width_top : Tendsto (fun i => width (T i)) l atTop :=
  (width_rate ht).huge (tendsto_log_atTop.comp ht) (by norm_num)

lemma depth_ratio : Tendsto (fun i => depth (T i) / mesh (T i)) l (𝓝 1) :=
  round_up (mesh_top ht)

lemma scale_ratio : Tendsto (fun i => weight (depth (T i)) / width (T i)^2) l (𝓝 (1/3)) := by
  have h := (depth_ratio ht).mul (depth_rate ht).lim
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 1] with i hi
  rw [width_sq hi,weight,div_mul_div_comm]

omit ht in
theorem valid {Q : α → ℕ} (hq : Tendsto Q l atTop) :
    Depth l Q (fun i => depth (Time.scale (Q i))) :=
  let t := Time.grows hq
  let h := tendsto_log_atTop.comp t
  ⟨hq,(depth_rate t).huge h (by norm_num),(depth_rate t).less (Rate.power t) h (by norm_num)⟩

end ProductBr.Moderate
