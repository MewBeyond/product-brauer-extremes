import ProductBr.StrictSlope

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Tilt

structure System {α : Type} (l : Filter α) (B x p : α → ℝ) (M : α → ℝ → ℝ)
    (φ D : ℝ → ℝ) (s : ℝ) : Prop where
  grow : Tendsto B l atTop
  costs : ∀ᶠ i in l, Bounds (x i) (p i) (M i)
  asymp (z : ℝ) : Rate l B (fun i => M i z) (φ z)
  profile : Profile φ D
  target : Tendsto (fun i => x i/B i) l (𝓝 (D s))
  active : 0 < s

variable {α : Type} {l : Filter α} {B x p : α → ℝ} {M : α → ℝ → ℝ}
  {φ D : ℝ → ℝ} {s : ℝ}
variable (H : System l B x p M φ D s)
include H

lemma System.left (t : ℝ) (h : s < t) :
    Tendsto (fun i => exp ((t-s)*x i)*M i s/M i t) l (𝓝 0) := by
  have h1 := H.target.const_mul (t-s)
  simp only [← mul_div_assoc] at h1
  exact ((Rate.exponential (f:=fun i => (t-s)*x i) h1).mul (H.asymp s)).less
    (H.asymp t) H.grow (H.profile.slopes h).1

lemma System.right (t u : ℝ) (h : t < u) :
    Tendsto (fun i => exp ((t-u)*(D u*B i))*M i u/M i t) l (𝓝 0) := by
  simp only [← mul_assoc]
  exact ((Rate.lin_exp H.grow ((t-u)*D u)).mul (H.asymp u)).less (H.asymp t) H.grow
    (H.profile.slopes h).2

lemma System.mid {t u : ℝ} (ht : s < t) (hu : t < u) :
    ∀ᶠ i in l, M i t/2 ≤ exp (t*(D u*B i))*p i := by
  have he := (H.left t ht).add (H.right t u hu)
  rw [zero_add] at he
  filter_upwards [H.costs,(H.asymp t).pos,
    he.eventually_le_const (show (0:ℝ)<1/2 by norm_num)] with i hi hm hh
  rw [← add_div,div_le_iff₀ hm] at hh
  linarith only [hi.split s t u (D u*B i) (H.active.trans ht) ht hu,hh]

end ProductBr.Tilt
