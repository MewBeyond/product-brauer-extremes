import ProductBr.Limits

noncomputable section
open Real Filter Topology
namespace ProductBr

/-- A logarithmic growth statement, including eventual strict positivity. -/
structure Rate {α : Type} (l : Filter α) (t f : α → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < f i
  lim : Tendsto (fun i => log (f i)/t i) l (𝓝 a)

namespace Rate

variable {α : Type} {l : Filter α} {f g t : α → ℝ} {a b : ℝ}

theorem congr (hf : Rate l t f a) (h : f =ᶠ[l] g) : Rate l t g a :=
  ⟨hf.pos.mp (h.mono fun _ e => e ▸ fun ha => ha),
    hf.lim.congr' (h.mono fun _ he => by simp only [he])⟩

theorem power (ht : Tendsto t l atTop) :
    Rate l (fun i => log (t i)) t 1 := by
  refine ⟨ht.eventually_gt_atTop _,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [ht.eventually_gt_atTop 1] with i hi
  exact (div_self (log_pos hi).ne').symm

theorem const (ht : Tendsto t l atTop) (hc : 0 < a) : Rate l t (fun _ => a) 0 :=
  ⟨Eventually.of_forall (fun _ => hc),tendsto_const_nhds.div_atTop ht⟩

theorem exponential (h : Tendsto (fun i => f i/t i) l (𝓝 a)) :
    Rate l t (fun i => exp (f i)) a :=
  ⟨Eventually.of_forall (fun _ => exp_pos _),by simpa only [log_exp] using h⟩

theorem mul (hf : Rate l t f a) (hg : Rate l t g b) :
    Rate l t (fun i => f i*g i) (a+b) := by
  refine ⟨(hf.pos.and hg.pos).mono fun _ h => mul_pos h.1 h.2, (hf.lim.add hg.lim).congr' ?_⟩
  filter_upwards [hf.pos,hg.pos] with i hi hj
  rw [log_mul hi.ne' hj.ne',add_div]

theorem div (hf : Rate l t f a) (hg : Rate l t g b) :
    Rate l t (fun i => f i/g i) (a-b) := by
  refine ⟨(hf.pos.and hg.pos).mono fun _ h => div_pos h.1 h.2, (hf.lim.sub hg.lim).congr' ?_⟩
  filter_upwards [hf.pos,hg.pos] with i hi hj
  rw [log_div hi.ne' hj.ne',sub_div]

theorem pow (hf : Rate l t f a) (n : ℕ) :
    Rate l t (fun i => f i^n) (n*a) := by
  refine ⟨hf.pos.mono fun _ hi => pow_pos hi _, (hf.lim.const_mul _).congr' ?_⟩
  filter_upwards with i
  rw [log_pow,mul_div_assoc]

theorem root (hf : Rate l t f a) :
    Rate l t (fun i => √(f i)) (a/2) := by
  refine ⟨hf.pos.mono fun _ hi => sqrt_pos.2 hi, (hf.lim.div_const 2).congr' ?_⟩
  filter_upwards [hf.pos] with i hi
  rw [log_sqrt hi.le]
  ring

theorem log_huge (hf : Rate l t f a) (ht : Tendsto t l atTop) (ha : 0 < a) :
    Tendsto (fun i => log (f i)) l atTop := by
  refine (hf.lim.pos_mul_atTop ha ht).congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with i hi
  exact div_mul_cancel₀ _ hi.ne'

theorem huge (hf : Rate l t f a) (ht : Tendsto t l atTop) (ha : 0 < a) :
    Tendsto f l atTop := by
  refine (tendsto_exp_atTop.comp (hf.log_huge ht ha)).congr' ?_
  exact hf.pos.mono (fun _ hi => exp_log hi)

theorem small (hf : Rate l t f a) (ht : Tendsto t l atTop) (ha : a < 0) :
    Tendsto f l (𝓝 0) := by
  refine (tendsto_exp_atBot.comp (hf.lim.neg_mul_atTop ha ht)).congr' ?_
  filter_upwards [hf.pos,ht.eventually_gt_atTop 0] with i hi ht'
  simp only [Function.comp_apply,div_mul_cancel₀ _ ht'.ne',exp_log hi]

theorem less (hf : Rate l t f a) (hg : Rate l t g b) (ht : Tendsto t l atTop) (h : a < b) :
    Tendsto (fun i => f i/g i) l (𝓝 0) :=
  (hf.div hg).small ht (sub_neg.mpr h)

theorem expand (hf : Rate l t f a) (ht : Tendsto t l atTop)
    (h : Tendsto (fun i => g i/f i) l (𝓝 b)) (hb : 0 < b) : Rate l t g a := by
  have hpos : ∀ᶠ i in l, 0 < g i := by
    filter_upwards [hf.pos,h.eventually (lt_mem_nhds hb)] with i hi hj
    exact (div_pos_iff_of_pos_right hi).mp hj
  refine ⟨hpos,?_⟩
  have h1 := ((h.log hb.ne').div_atTop ht).add hf.lim
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hf.pos,hpos] with i hi hj
  rw [log_div hj.ne' hi.ne',sub_div,sub_add_cancel]

end Rate

end ProductBr
