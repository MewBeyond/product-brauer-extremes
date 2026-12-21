import ProductBr.ModeratePoisson

noncomputable section
open Real Finset Filter Topology ProductBr.Moderate
namespace ProductBr

lemma relative_sandwich {α : Type} {l : Filter α} {p g f a r : α → ℝ}
    (h : ∀ᶠ i in l, f i - r i ≤ p i ∧ p i ≤ g i + r i) (ha : ∀ᶠ i in l, 0 < a i)
    (hf : Tendsto (fun i => f i / a i) l (𝓝 1)) (hg : Tendsto (fun i => g i / a i) l (𝓝 1))
    (hr : Tendsto (fun i => r i / a i) l (𝓝 0)) : Tendsto (fun i => p i / a i) l (𝓝 1) := by
  have h1 := hf.sub hr
  have h2 := hg.add hr
  rw [sub_zero] at h1
  rw [add_zero] at h2
  refine squeeze_one h1 h2 ?_
  filter_upwards [h,ha] with i he hp
  rw [← sub_div,← add_div]
  exact ⟨div_le_div_of_nonneg_right he.1 hp.le,div_le_div_of_nonneg_right he.2 hp.le⟩

namespace Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {rho : ℝ} (B : ∀ i, Columns κ (S i).E rho)
include H

theorem moderate (hr : 1/2 ≤ rho ∧ rho ≤ 1) (b : α → κ → Bool) (x : α → κ → ℝ)
    (hpos : ∀ j, ∀ᶠ i in l, 0 ≤ x i j)
    (hx : ∀ j, Tendsto (fun i => x i j / width (Time.scale (S i).Q)) l (𝓝 0)) :
    Tendsto (fun i => (S i).P.pr (fun a => exceed (b i)
      (fun j => Moderate.level (rho*Time.scale (S i).Q) (b i j) (x i j)) ((S i).values (B i) a)) /
      ∏ j, Normal.main (b i j) (√(rho*Time.scale (S i).Q)) (x i j)) l (𝓝 1) := by
  let k := Fintype.card κ
  obtain ⟨C,hc,_,hk,geo⟩ := H.budget k
  let u := fun i => depth (Time.scale (S i).Q)
  let z := fun i => Window.radius d F C (u i)
  have hu := valid H.grow
  have hq := poisson H.grow F hc hr
  have hbound := ((hu.valid F hc).and geo).mono fun i h =>
    (S i).sandwich (B i) h.1 h.2 (by omega) (by dsimp [k]; omega) hk hr (b i)
      (fun j => Moderate.level (rho*Time.scale (S i).Q) (b i j) (x i j))
  have hmain := Rate.product (κ:=κ) (p:=fun i j =>
    Normal.main (b i j) (√(rho*Time.scale (S i).Q)) (x i j))
    (v:=fun _ => 0) (fun j => hq.center.main_rate (fun i => b i j) (hx j))
  rw [sum_const_zero] at hmain
  have hpay := hu.payment_small hmain d k (by positivity) hc
  have hz := radius_ratio H.grow d F C
  have hn : Tendsto (fun i => -z i / mesh (Time.scale (S i).Q)) l
      (𝓝 (-(Window.slope d C+1))) := by simpa only [neg_div] using hz.neg
  refine relative_sandwich hbound hmain.pos (product_one ?_) (product_one ?_) hpay
  · exact fun j => hq.shifted_tail (fun i => b i j) (hpos j) (hx j) hz
  intro j
  simp only [sub_eq_add_neg]
  exact hq.shifted_tail (fun i => b i j) (hpos j) (hx j) hn

end Regime

end ProductBr
