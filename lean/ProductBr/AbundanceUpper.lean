import ProductBr.StarBound
import ProductBr.Rare

noncomputable section
open Real Filter Topology
namespace ProductBr

namespace Study

variable {d F : ℕ} (S : Study d F)

def hits (c : Label) (b : Bool) (z : ℝ) := S.total (S.event c b z)

lemma hits_pos (c : Label) (b : Bool) (z : ℝ) (x : S.sample) :
    0 < S.hits c b z x ↔ ∃ e, z < sign b * S.W c e x :=
  S.total_iff _ x

lemma hits_nn (c : Label) (b : Bool) (z : ℝ) (x : S.sample) :
    0 ≤ S.hits c b z x := S.total_nn _ _

end Study

namespace Run

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F}
  {B z : α → ℝ} {c : Label} {b : Bool} {w : ℝ} (H : Run l S B c b z w)
include H
variable {β : ℝ} (G : Rate l B (fun i => (S i).M) β)
include G

theorem few {a : ℝ} (ha : β-w < a) :
    Rare l (fun i => (S i).P) (fun i x => exp (a*B i) ≤ (S i).hits c b (z i) x) := by
  obtain ⟨δ,hδ,hd⟩ := exists_between (show 0 < a-(β-w) by linarith)
  have h1 := (G.mul (Rate.lin_exp H.speed (-w+δ))).less
    (Rate.lin_exp H.speed a) H.speed (by linarith)
  refine rare_of_bound h1 ?_
  filter_upwards [H.uniform hδ] with i hi
  exact ((S i).upper_count _ (exp_pos _)).trans
    (div_le_div_of_nonneg_right hi.mean.2 (exp_pos _).le)

theorem absent (ha : β < w) :
    Rare l (fun i => (S i).P) (fun i x => 0 < (S i).hits c b (z i) x) := by
  obtain ⟨δ,hδ,hd⟩ := exists_between (sub_pos.mpr ha)
  have h1 := (G.mul (Rate.lin_exp H.speed (-w+δ))).small H.speed (by linarith)
  refine rare_of_bound h1 ?_
  filter_upwards [H.uniform hδ] with i hi
  exact ((S i).empty_upper _).trans hi.mean.2

end Run

end ProductBr
