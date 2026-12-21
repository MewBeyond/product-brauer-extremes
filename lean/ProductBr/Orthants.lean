import ProductBr.NormalCDF
import ProductBr.Intermediate

noncomputable section
open Real Finset Filter Topology ProductBr.Extreme
namespace ProductBr

namespace Study

variable {d F : ℕ} (S : Study d F) {κ : Type} {rho : ℝ}

def standard (B : Columns κ S.E rho) (x : S.sample) (j : κ) :=
  (S.values B x j - rho*S.T)/√(rho*S.T)

end Study

namespace Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {κ : Type} [Fintype κ] [DecidableEq κ] {rho : ℝ} (B : ∀ i, Columns κ (S i).E rho)
variable (hr : 1/2 ≤ rho ∧ rho ≤ 1)
include H hr

lemma orthant (b : κ → Bool) (x : κ → ℝ) (hx : ∀ j, 0 ≤ x j) :
    Tendsto (fun i => (S i).P.pr (fun y => ∀ j, x j <
      sign (b j) * (S i).standard (B i) y j)) l (𝓝 (∏ j, Normal.bar (x j))) := by
  have he : Tendsto (fun i => Moderate.sixth (Time.scale (S i).Q)) l atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp H.index).atTop_div_const
      (by norm_num : (0:ℝ) < 6))
  have ht := H.gaussian_tails B hr (fun _ => b) (fun _ => x)
    (fun j => .of_forall fun _ => hx j) (fun j => tendsto_const_nhds.div_atTop he)
  have h := ht.mul_const (∏ j, Normal.bar (x j))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [H.index.eventually_gt_atTop 0] with i hi
  have hp := sqrt_pos.mpr (mul_pos (by linarith [hr.1] : 0 < rho) hi)
  rw [div_mul_cancel₀ _ (prod_pos (fun j _ => Normal.positive (x j))).ne']
  refine (S i).P.pr_cong fun y => forall_congr' fun j => ?_
  simp only [Study.standard,Study.T,← mul_div_assoc,lt_div_iff₀ hp]

lemma select_orthant (x : κ → ℝ) (f : κ → Bool) :
    Tendsto (fun i => (S i).P.pr (fun y => ∀ j, f j = true → |x j| <
      sign (Normal.side (x j)) * (S i).standard (B i) y j))
        l (𝓝 (∏ j, Normal.endpoint (x j) (f j))) := by
  let J := {j // f j = true}
  let C : ∀ i, Columns J (S i).E rho := fun i =>
    ⟨fun j => (B i).edge j.1,fun j => (B i).kind j.1,
     fun j => (B i).density_eq j.1,fun _ _ h1 h2 => Subtype.ext ((B i).unique _ _ h1 h2)⟩
  have h1 : (∏ j, Normal.endpoint (x j) (f j)) = ∏ j : J, Normal.bar |x j.val| := by
    simp only [Normal.endpoint,← prod_filter]
    exact prod_subtype _ (fun _ => by simp) _
  rw [h1]
  refine (H.orthant C hr (fun j => Normal.side (x j.val)) (fun j => |x j.val|)
    (fun _ => abs_nonneg _)).congr fun i => ?_
  exact (S i).P.pr_cong fun y => ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h j.1 j.2⟩

end Regime

end ProductBr
