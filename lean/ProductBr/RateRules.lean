import ProductBr.LogRate
import Mathlib.Algebra.BigOperators.Field

noncomputable section
open Real Finset Filter Topology
namespace ProductBr

variable {α : Type} {l : Filter α} {f g t : α → ℝ} {a b : ℝ}

/-- At a strictly positive logarithmic rate the quantity tends to infinity.
Rounding the sieve depth upwards therefore preserves the rate. -/
lemma Rate.ceil (hf : Rate l t f a) (ht : Tendsto t l atTop) (ha : 0 < a) :
    Rate l t (fun i => (⌈f i⌉₊:ℝ)) a :=
  hf.expand ht (round_up (hf.huge ht ha)) zero_lt_one

lemma Rate.logarithm (hf : Tendsto f l atTop) :
    Rate l (fun i => log (f i)) (fun i => log (f i)) 0 := by
  have hh := tendsto_log_atTop.comp hf
  exact ⟨hh.eventually_gt_atTop _,log_div_self hh⟩

lemma Rate.lin_exp (ht : Tendsto t l atTop) (a : ℝ) : Rate l t (fun i => exp (a*t i)) a := by
  refine Rate.exponential (tendsto_const_nhds.congr' ?_)
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  exact (mul_div_cancel_right₀ _ hi.ne').symm

lemma Rate.mixed (hf : Rate l t f a) (hg : Rate l t g b) (ht : Tendsto t l atTop) (hab : a < b) :
    Rate l t (fun i => f i + g i) b := by
  have h := (hf.less hg ht hab).add_const 1
  refine hg.expand ht ?_ (by norm_num : (0:ℝ) < 0+1)
  refine h.congr' ?_
  filter_upwards [hg.pos] with i hi
  rw [add_div,div_self hi.ne']

theorem Rate.product {κ : Type} [Fintype κ] {p : α → κ → ℝ} {v : κ → ℝ}
    (h : ∀ j, Rate l t (fun i => p i j) (v j)) :
    Rate l t (fun i => ∏ j, p i j) (∑ j, v j) := by
  have hpos := eventually_all.mpr (fun j => (h j).pos)
  refine ⟨hpos.mono fun _ hp => prod_pos (fun i _ => hp i),?_⟩
  refine (tendsto_finset_sum univ (fun j _ => (h j).lim)).congr' ?_
  filter_upwards [hpos] with i hi
  rw [log_prod _ _ (fun j _ => (hi j).ne'),sum_div]

theorem product_one {κ : Type} [Fintype κ] {p q : α → κ → ℝ}
    (h : ∀ j, Tendsto (fun i => p i j / q i j) l (𝓝 1)) :
    Tendsto (fun i => (∏ j, p i j) / ∏ j, q i j) l (𝓝 1) := by
  simpa only [prod_div_distrib,prod_const_one] using
    tendsto_finset_prod (a:=fun _ : κ => (1:ℝ)) univ (fun j _ => h j)

/-- Transfer a common rate from two positive comparison probabilities
when the additive error is negligible relative to each of them. -/
lemma Rate.sandwich {r p : α → ℝ} (ht : Tendsto t l atTop)
    (hf : Rate l t f a) (hg : Rate l t g a)
    (hlo : ∀ᶠ i in l, f i-r i ≤ p i) (hhi : ∀ᶠ i in l, p i ≤ g i+r i)
    (hr1 : Tendsto (fun i => r i/f i) l (𝓝 0)) (hr2 : Tendsto (fun i => r i/g i) l (𝓝 0)) :
    Rate l t p a := by
  have hu : Rate l t (fun i => g i+r i) a := by
    refine hg.expand ht (b:=1) ?_ zero_lt_one
    have h := hr2.const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hg.pos] with i h
    rw [add_div,div_self h.ne']
  have hl : Rate l t (fun i => f i-r i) a := by
    refine hf.expand ht (b:=1) ?_ zero_lt_one
    have h := hr1.const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hf.pos] with i he
    rw [sub_div,div_self he.ne']
  have hp := (hl.pos.and hlo).mono fun i h => h.1.trans_le h.2
  refine ⟨hp,tendsto_of_tendsto_of_tendsto_of_le_of_le' hl.lim hu.lim ?_ ?_⟩
  · filter_upwards [hl.pos,hlo,ht.eventually_gt_atTop 0] with i h1 h2 h3
    exact div_le_div_of_nonneg_right (log_le_log h1 h2) h3.le
  filter_upwards [hp,hhi,ht.eventually_gt_atTop 0] with i h1 h2 h3
  exact div_le_div_of_nonneg_right (log_le_log h1 h2) h3.le

end ProductBr
