import ProductBr.Lattice
import ProductBr.Chernoff

noncomputable section
open Real Finset
namespace ProductBr.Normal

variable {x y t δ : ℝ} {b : Bool}

theorem interval_mass (hxy : x ≤ y) {s : Finset ℕ} (hs : ∀ n, n ∈ s ↔ band b t x y n) :
    ∑ n ∈ s, Poi.mass (t^2) n = prob b t x - prob b t y := by
  let A := fun n => x < loc b t n
  let B := fun n => y < loc b t n
  have he : ∀ n, Poi.mass (t^2) n * bit (A n) - Poi.mass (t^2) n * bit (B n) =
      if n ∈ s then Poi.mass (t^2) n else 0 := by
    intro n
    simp only [hs,band]
    by_cases h : y < loc b t n
    · simp [A,B,h,hxy.trans_lt h,h.not_ge]
    by_cases h' : x < loc b t n <;> simp [A,B,h,h',le_of_not_gt h]
  unfold prob Poi.pr
  rw [← (Poi.restricted (sq_nonneg _) A).tsum_sub (Poi.restricted (sq_nonneg _) B)]
  simp_rw [he]
  rw [tsum_eq_sum (s:=s) (fun k hk => if_neg hk)]
  exact sum_congr rfl fun _ hi => (if_pos hi).symm

lemma compare_exp {a l c : ℝ} (ha : 0 < a) (hl : 0 < l)
    (h : |log a - log l - c| ≤ δ) :
    exp (c-δ)*l ≤ a ∧ a ≤ exp (c+δ)*l := by
  rw [abs_le] at h
  rw [← log_le_log_iff (by positivity : 0 < exp (c-δ)*l) ha,
    ← log_le_log_iff ha (by positivity),log_mul (exp_pos _).ne' hl.ne',
    log_mul (exp_pos _).ne' hl.ne',log_exp,log_exp]
  constructor <;> linarith [h.1,h.2]

theorem interval_est (b : Bool) (ht : 0 < t) (hx : -t ≤ x)
    (hxy : x ≤ y) (hy : y ≤ t)
    (hl : ∀ n, band b t x y n →
      |log (Poi.mass (t^2) n) - log (cell t (loc b t n)) - cube b t x| ≤ δ) :
    exp (cube b t x-δ) * (bar x - bar (y-1/t)) ≤ prob b t x ∧
      prob b t x ≤ exp (cube b t x+δ) * bar (x-1/t) + prob b t y := by
  obtain ⟨s,hs,hs₁,hs₂⟩ := lattice b ht hx hxy hy
  have e := interval_mass hxy hs
  have hz : ∀ n ∈ s, exp (cube b t x-δ) * cell t (loc b t n) ≤ Poi.mass (t^2) n ∧
      Poi.mass (t^2) n ≤ exp (cube b t x+δ) * cell t (loc b t n) :=
    fun n hn => compare_exp (Poi.pos (by positivity) _) (cell_pos ht _)
      (hl n ((hs _).mp hn))
  constructor
  · refine (mul_le_mul_of_nonneg_left hs₁ (exp_pos _).le).trans ?_
    rw [mul_sum]
    exact (sum_le_sum (fun i hi => (hz i hi).1)).trans
      (e.trans_le (sub_le_self _ (Poi.pr_nn (sq_nonneg _) _)))
  rw [← sub_le_iff_le_add,← e]
  refine (sum_le_sum (fun i hi => (hz i hi).2)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hs₂ (exp_pos _).le

end ProductBr.Normal
