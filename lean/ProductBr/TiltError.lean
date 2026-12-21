import ProductBr.Criterion

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Tilt

variable {α : Type} {l : Filter α} {B m z : α → ℝ} {b : Bool} {w : ℝ}
variable {a c : α → ℝ} {a₀ s : ℝ} {φ D : ℝ → ℝ}
  (H : Criterion l B m z b w a c a₀ s φ D)
include H

lemma Criterion.laplace {r : α → ℝ} {K : α → ℝ → ℝ} {C : ℝ}
    (hr : Tendsto (fun i => (r i-m i)/B i) l (𝓝 0))
    (he : ∀ᶠ i in l, ∀ u, |K i u - poissonK (r i) u| ≤ cost u * C) (t : ℝ) :
    Rate l B (fun i => exp (shift (K i) b (a i) (c i) t)) (φ t) := by
  let y := fun i => jump b (a i) t
  have hj : Tendsto y l (𝓝 (jump b a₀ t)) := (H.bounded.const_mul t).mul_const (sign b)
  have h1 := hr.mul (hj.rexp.sub_const 1)
  have h2 := (((hj.rexp.sub_const 1).pow 2).mul hj.abs.rexp).mul_const C
  have he' : Tendsto (fun i => (K i (y i)-poissonK (r i) (y i))/B i) l (𝓝 0) := by
    refine squeeze_zero (h2.div_atTop H.speed) ?_
    filter_upwards [he,H.speed.eventually_gt_atTop 0] with i hi hp
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hi (y i)) hp.le
  have h := ((H.generating t).add h1).add he'
  rw [zero_mul,add_zero,add_zero] at h
  apply Rate.exponential
  refine h.congr fun i => ?_
  unfold shift poissonK y
  ring

theorem Criterion.rate {r y : α → ℝ} {K : α → ℝ → ℝ} {C : ℝ} {P : α → Bool → ℝ → ℝ}
    (hr : Tendsto (fun i => (r i-m i)/B i) l (𝓝 0))
    (he : ∀ᶠ i in l, ∀ u, |K i u - poissonK (r i) u| ≤ cost u * C)
    (hp : ∀ᶠ i in l, Laplace (P i) (K i))
    (hy : Tendsto (fun i => (y i-z i)/B i) l (𝓝 0)) :
    Rate l B (fun i => P i b (y i)) (-w) := by
  have hs : System l B (fun i => transform b (a i) (c i) (y i)) (fun i => P i b (y i))
      (fun i t => exp (shift (K i) b (a i) (c i) t)) φ D s :=
    ⟨H.speed,(hp.and H.positive).mono fun i hi => hi.1 b (a i) (c i) (y i) hi.2,
      H.laplace hr he,H.profile,H.moved hy,H.active⟩
  rw [← H.value]
  exact hs.rate

end ProductBr.Tilt
