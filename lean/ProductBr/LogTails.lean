import ProductBr.TiltError

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Tilt

variable {α : Type} {l : Filter α} {B m z : α → ℝ} {b : Bool} {w : ℝ}
variable {r y : α → ℝ} (H : Aim l B m z b w)
include H

theorem Aim.poisson (hp : ∀ᶠ i in l, 0 ≤ r i)
    (hr : Tendsto (fun i => (r i-m i)/B i) l (𝓝 0))
    (hy : Tendsto (fun i => (y i-z i)/B i) l (𝓝 0)) :
    Rate l B (fun i => tail (r i) b (y i)) (-w) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := H
  exact h.rate (C:=0) (K:=fun i => poissonK (r i)) (P:=fun i => tail (r i)) hr
    (.of_forall fun _ _ => by simp) (hp.mono fun _ hi => poisson_laplace hi) hy

theorem Aim.bernoulli {ι : α → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (D : ∀ i, ι i → Law Bool) {C : ℝ}
    (hr : Tendsto (fun i => (expected (D i)-m i)/B i) l (𝓝 0))
    (he : ∀ᶠ i in l, squares (D i) ≤ C)
    (hy : Tendsto (fun i => (y i-z i)/B i) l (𝓝 0)) :
    Rate l B (fun i => coinTail (D i) b (y i)) (-w) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := H
  refine h.rate (C:=C) (K:=fun i => bernoulliK (D i)) (P:=fun i => coinTail (D i))
    hr ?_ (.of_forall fun i => bernoulli_laplace (D i)) hy
  exact he.mono fun i hi u => (bernoulli_cost (D i) u).trans
    (mul_le_mul_of_nonneg_left hi (by unfold cost; positivity))

end ProductBr.Tilt
