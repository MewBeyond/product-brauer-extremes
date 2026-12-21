import ProductBr.Expectation

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F) {C : ℝ} {u h : ℕ}
  (c : Label) (e : S.E) (v : S.V) (y : S.Ω v)

def goodCenter (C B : ℝ) :=
  |Tilt.expected (S.coin c e v y C (depth B)) - density c * S.T| ≤ tolerance B

theorem rare_center {B : ℝ} (hv : v ∈ S.graph.ends e) (hw : Valid S.Q F C (depth B))
    (geo : S.Level h C) (hn : 1 ≤ h) (he : residual S.Q C ≤ 1)
    (hb : |S.middle c e v C (depth B) - density c * S.T| ≤ tolerance B / 2) :
    (S.U v).pr (fun x => ¬S.goodCenter c e v x C B) ≤ exception d B := by
  let f := fun x => Tilt.expected (S.coin c e v x C (depth B))
  let a := S.middle c e v C (depth B)
  have hp := tol_pos B
  rw [exception,le_div_iff₀' (by positivity)]
  refine le_trans ?_ ((S.mean_square c e v hv hw geo hn).trans (add_le_add_left he _))
  refine le_trans ?_ ((S.U v).chebyshev f a (tolerance B/2) (by positivity))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (S.U v).pr_mono fun x hx => ?_
  change ¬ |f x - density c * S.T| ≤ tolerance B at hx
  change |a-density c*S.T| ≤ tolerance B/2 at hb
  linarith [abs_sub_le (f x) a (density c*S.T)]

lemma center_typical {B : ℝ} (h : S.goodCenter c e v y C B) :
    |Tilt.expected (S.coin c e v y C (depth B)) - density c * S.T| ≤ tolerance B := h

end ProductBr.Study
