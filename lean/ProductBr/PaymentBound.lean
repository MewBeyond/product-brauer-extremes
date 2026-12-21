import ProductBr.Payment

noncomputable section
open Real Filter Topology ProductBr.Window
namespace ProductBr

theorem Rate.rescale {α : Type} {l : Filter α} {f g t : α → ℝ} {a b : ℝ}
    (h : Rate l t f a) (hb : Tendsto (fun i => t i / g i) l (𝓝 b))
    (ht : ∀ᶠ i in l, 0 < t i) : Rate l g f (a*b) :=
  ⟨h.pos,ratio_chain ht h.lim hb⟩

namespace Depth

variable {α : Type} {l : Filter α} {Q u : α → ℕ} {d F : ℕ} {C rho : ℝ}
  (H : Depth l Q u)
include H
variable {f : α → ℝ} (hf : Rate l (fun i => weight (u i)) f 0)
include hf

lemma negligible_Q (a : ℝ) (ha : a < 0) :
    Tendsto (fun i => exp (a*log (Q i))/f i) l (𝓝 0) :=
  (Rate.lin_exp H.log_top a).less
    (hf.rescale H.light (H.weight_top.eventually_gt_atTop _)) H.log_top (by simpa)

lemma residual_small (C : ℝ) :
    Tendsto (fun i => Window.residual (Q i) C / f i) l (𝓝 0) := by
  have h := (H.negligible_Q hf (-1/4) (by norm_num)).const_mul C
  rw [mul_zero] at h
  exact h.congr fun i => by unfold Window.residual; rw [mul_div_assoc]; congr 3; ring

lemma zero_small (d : ℕ) (hc : 1 ≤ C) :
    Tendsto (fun i => zeroPrice (Q i) d C / f i) l (𝓝 0) := by
  have hp : 0 < scale C := by unfold scale; linarith
  have h := ((H.negligible_Q hf (-(1 / scale C)) (by exact neg_neg_of_pos (by positivity))).const_mul
    (4*(d:ℝ))).add (H.residual_small hf C)
  rw [mul_zero,zero_add] at h
  refine h.congr fun i => ?_
  rw [zeroPrice,add_div,mul_div_assoc,top]
  congr 4
  ring

lemma price_small (C : ℝ) :
    Tendsto (fun i => price (Q i) C (u i) / f i) l (𝓝 0) := by
  have h := ((H.save_rate.less hf H.weight_top (by norm_num)).const_mul (1+2*exp 2)).add
    (H.residual_small hf C)
  rw [mul_zero,zero_add] at h
  exact h.congr fun i => by rw [price,add_div,mul_div_assoc]

theorem fixed_small (d : ℕ) (hc : 1 ≤ C) :
    Tendsto (fun i => (zeroPrice (Q i) d C + price (Q i) C (u i)) / f i) l (𝓝 0) :=
  by simpa only [add_zero,← add_div] using (H.zero_small hf d hc).add (H.price_small hf C)

theorem payment_small (d : ℕ) (k : ℝ) (hk : 0 ≤ k) (hc : 1 ≤ C) :
    Tendsto (fun i => payment (Q i) d k C (u i) / f i) l (𝓝 0) := by
  have h₁ := ((H.zero_small hf d hc).const_mul k).add (H.price_small hf C)
  have h₂ := (H.penalty_rate k (20*(d:ℝ)^2)).less hf H.weight_top (neg_neg_of_pos (by positivity))
  have h := h₁.add h₂
  rw [mul_zero,zero_add,zero_add] at h
  exact h.congr fun i => by rw [payment,add_div,add_div,mul_div_assoc]

end Depth

end ProductBr
