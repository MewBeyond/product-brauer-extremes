import ProductBr.Bernoulli

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Tilt

/-- A witness consists entirely of deterministic scales and a limiting
convex function. Both random models are passed through the same test. -/
structure Criterion {α : Type} (l : Filter α) (B m z : α → ℝ) (b : Bool) (w : ℝ)
    (a c : α → ℝ) (a₀ s : ℝ) (φ D : ℝ → ℝ) : Prop where
  speed : Tendsto B l atTop
  positive : ∀ᶠ i in l, 0 < a i
  bounded : Tendsto a l (𝓝 a₀)
  active : 0 < s
  profile : Profile φ D
  value : φ s - s*D s = -w
  target : Tendsto (fun i => transform b (a i) (c i) (z i) / B i) l (𝓝 (D s))
  generating (t : ℝ) : Tendsto (fun i =>
    shift (poissonK (m i)) b (a i) (c i) t / B i) l (𝓝 (φ t))

def Aim {α : Type} (l : Filter α) (B m z : α → ℝ) (b : Bool) (w : ℝ) : Prop :=
  ∃ a c a₀ s φ D, Criterion l B m z b w a c a₀ s φ D

variable {α : Type} {l : Filter α} {B m z : α → ℝ} {b : Bool} {w : ℝ}
variable {a c : α → ℝ} {a₀ s : ℝ} {φ D : ℝ → ℝ}
  (H : Criterion l B m z b w a c a₀ s φ D)
include H

theorem Criterion.pull {β : Type} {n : Filter β} {u : β → α} (hu : Tendsto u n l) :
    Criterion n (fun i => B (u i)) (fun i => m (u i)) (fun i => z (u i)) b w
      (fun i => a (u i)) (fun i => c (u i)) a₀ s φ D :=
  ⟨H.speed.comp hu,hu.eventually H.positive,H.bounded.comp hu,H.active,H.profile,H.value,
    H.target.comp hu,fun t => (H.generating t).comp hu⟩

omit H in
theorem Aim.pull (h : Aim l B m z b w) {β : Type} {n : Filter β} {u : β → α}
    (hu : Tendsto u n l) :
    Aim n (fun i => B (u i)) (fun i => m (u i)) (fun i => z (u i)) b w := by
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  exact ⟨_,_,_,_,_,_,h.pull hu⟩

lemma Criterion.moved {y : α → ℝ} (hy : Tendsto (fun i => (y i-z i)/B i) l (𝓝 0)) :
    Tendsto (fun i => transform b (a i) (c i) (y i) / B i) l (𝓝 (D s)) := by
  have h := H.target.add (H.bounded.mul hy)
  rw [mul_zero,add_zero] at h
  exact h.congr fun i => by unfold transform; ring

end ProductBr.Tilt
