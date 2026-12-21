import ProductBr.Sixth
import ProductBr.JointModerate

noncomputable section
open Real Finset Filter Topology ProductBr.Moderate
namespace ProductBr.Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {rho : ℝ} (B : ∀ i, Columns κ (S i).E rho)
include H

theorem joint_tails (hr : 1/2 ≤ rho ∧ rho ≤ 1) (b : α → κ → Bool) (x : α → κ → ℝ)
    (hpos : ∀ j, ∀ᶠ i in l, 0 ≤ x i j)
    (hx : ∀ j, Tendsto (fun i => x i j / width (Time.scale (S i).Q)) l (𝓝 0)) :
    Tendsto (fun i => (S i).P.pr (fun a => ∀ j,
      x i j * √(rho*Time.scale (S i).Q) <
        sign (b i j) * ((S i).values (B i) a j - rho*Time.scale (S i).Q)) /
        ∏ j, Normal.main (b i j) (√(rho*Time.scale (S i).Q)) (x i j)) l (𝓝 1) := by
  refine (H.moderate B hr b x hpos hx).congr fun i => ?_
  congr 2
  funext a
  apply propext
  unfold exceed
  apply forall_congr'
  intro j
  simp only [Moderate.level,mul_sub,lt_sub_iff_add_lt']

theorem gaussian_tails (hr : 1/2 ≤ rho ∧ rho ≤ 1) (b : α → κ → Bool) (x : α → κ → ℝ)
    (hpos : ∀ j, ∀ᶠ i in l, 0 ≤ x i j)
    (hx : ∀ j, Tendsto (fun i => x i j / sixth (Time.scale (S i).Q)) l (𝓝 0)) :
    Tendsto (fun i => (S i).P.pr (fun a => ∀ j,
      x i j * √(rho*Time.scale (S i).Q) <
        sign (b i j) * ((S i).values (B i) a j - rho*Time.scale (S i).Q)) /
        ∏ j, Normal.bar (x i j)) l (𝓝 1) := by
  have h1 := H.joint_tails B hr b x hpos (fun j => within H.index (hx j))
  have h2 : ∀ j, Tendsto (fun i =>
      Normal.main (b i j) (√(rho*Time.scale (S i).Q)) (x i j) / Normal.bar (x i j)) l (𝓝 1) := by
    intro j
    have h := (cube_small H.index (by linarith [hr.1] : 0 < rho) (fun i => b i j) (hx j)).rexp
    rw [exp_zero] at h
    exact h.congr fun i => (mul_div_cancel_left₀ _ (Normal.positive _).ne').symm
  have h3 := product_one (p:=fun i j =>
    Normal.main (b i j) (√(rho*Time.scale (S i).Q)) (x i j)) (q:=fun i j => Normal.bar (x i j)) h2
  simpa only [one_mul] using ratio_chain
    (.of_forall fun _ => prod_pos (fun _ _ => Normal.main_pos _ _ _)) h1 h3

end ProductBr.Regime
