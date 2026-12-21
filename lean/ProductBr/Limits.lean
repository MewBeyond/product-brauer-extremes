import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Real Filter Topology
namespace ProductBr

variable {α : Type} {l : Filter α} {f g h : α → ℝ} {a b : ℝ}

lemma squeeze_zero (hg : Tendsto g l (𝓝 0)) (he : ∀ᶠ i in l, |f i| ≤ g i) :
    Tendsto f l (𝓝 0) :=
  (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun _ => abs_nonneg _) he)

lemma squeeze_one (hf : Tendsto f l (𝓝 1)) (hg : Tendsto g l (𝓝 1))
    (hl : ∀ᶠ i in l, f i ≤ h i ∧ h i ≤ g i) : Tendsto h l (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hg (hl.mono fun _ hi => hi.1)
    (hl.mono fun _ hi => hi.2)

lemma log_div_self (ht : Tendsto f l atTop) :
    Tendsto (fun i => log (f i)/f i) l (𝓝 0) := by
  have he := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_log_atTop.comp ht)
  refine he.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  simp only [Function.comp_apply,pow_one,exp_neg,exp_log hi,div_eq_mul_inv]

lemma log_ratio_one (hf : ∀ᶠ i in l, 0 < f i) (hg : ∀ᶠ i in l, 0 < g i)
    (h : Tendsto (fun i => log (f i) - log (g i)) l (𝓝 0)) :
    Tendsto (fun i => f i/g i) l (𝓝 1) := by
  have he := h.rexp
  rw [exp_zero] at he
  refine he.congr' ?_
  filter_upwards [hf,hg] with i h1 h2
  rw [exp_sub,exp_log h1,exp_log h2]

lemma ratio_zero_of_log (hf : ∀ᶠ i in l, 0 < f i) (hg : ∀ᶠ i in l, 0 < g i)
    (h : Tendsto (fun i => log (f i) - log (g i)) l atBot) :
    Tendsto (fun i => f i/g i) l (𝓝 0) := by
  refine (tendsto_exp_atBot.comp h).congr' ?_
  filter_upwards [hf,hg] with i h1 h2
  simp only [Function.comp_apply,exp_sub,exp_log h1,exp_log h2]

lemma ratio_chain (hg : ∀ᶠ i in l, 0 < g i)
    (h1 : Tendsto (fun i => f i/g i) l (𝓝 a))
    (h2 : Tendsto (fun i => g i/h i) l (𝓝 b)) :
    Tendsto (fun i => f i/h i) l (𝓝 (a*b)) := by
  refine (h1.mul h2).congr' ?_
  filter_upwards [hg] with i hi
  exact div_mul_div_cancel₀ hi.ne'

lemma near_one (hg : ∀ᶠ i in l, 0 < g i) (hf : Tendsto (fun i => f i / g i) l (𝓝 1)) :
    ∀ᶠ i in l, 0 < f i := by
  filter_upwards [hg,hf.eventually (lt_mem_nhds zero_lt_one)] with i hi hq
  exact (div_pos_iff_of_pos_right hi).mp hq

lemma negligible (hg : ∀ᶠ i in l, 0 < g i) (h : Tendsto (fun i => f i / g i) l (𝓝 0)) :
    ∀ᶠ i in l, f i ≤ g i := by
  filter_upwards [hg,h.eventually_le_const zero_lt_one] with i hi he
  exact (div_le_one hi).mp he

lemma round_up (ht : Tendsto f l atTop) :
    Tendsto (fun i => (⌈f i⌉₊:ℝ)/f i) l (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht)
  rw [add_zero] at h1
  refine squeeze_one tendsto_const_nhds h1 ?_
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  rw [one_le_div hi,div_le_iff₀ hi,add_mul,div_mul_cancel₀ _ hi.ne',one_mul]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one hi.le).le⟩

end ProductBr
