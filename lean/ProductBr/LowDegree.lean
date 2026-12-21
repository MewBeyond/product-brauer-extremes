import ProductBr.NeighborVariance

noncomputable section
open Finset Real Filter Topology
namespace ProductBr

lemma Law.lower_event {Ω : Type} [Fintype Ω] (P : Law Ω) {f : Ω → ℝ} {x y : ℝ}
    (D : Ω → Prop) (hm : 0 < P.E f) (hy : P.variance f ≤ P.E f + y)
    (hx : x ≤ P.E f/2) (h : ∀ z, D z → f z ≤ x) :
    P.pr D ≤ 4 / P.E f + 4*y/(P.E f)^2 := by
  refine (P.pr_mono fun z hz => (h z hz).trans hx).trans ?_
  have he := P.failure f hm.le |>.trans (mul_le_mul_of_nonneg_left hy (by norm_num))
  exact (le_div_iff₀' (pow_pos hm 2) |>.mpr he).trans (le_of_eq (by field_simp))

namespace Study.Estimates

variable {d F : ℕ} {S : Study d F} {A : S.E → S.sample → Prop}
  {L U J ε K : ℝ} (H : S.Estimates A L U J ε)
include H

theorem low (hL : 0 < L) (hJ : 0 ≤ J) (hK : 0 < K) (hkm : K ≤ S.M)
    (hd : ∀ v, ((S.graph.star v).card:ℝ) ≤ K) :
    S.P.pr (fun x => S.total A x ≤ K*L/4) ≤ 4/(K*L) + 8*K*J/(S.M*L^2) := by
  have hm := hK.trans_le hkm
  have he := (mul_pos hm hL).trans_le H.mean.1
  have ht := (mul_le_mul_of_nonneg_right hkm hL.le).trans H.mean.1
  refine (S.P.lower_event (f:=S.total A) (x:=K*L/4) _ he (H.variance hJ hd)
    (by linarith [mul_pos hK hL]) (fun _ h => h)).trans ?_
  refine add_le_add (div_le_div_of_nonneg_left (by norm_num) (mul_pos hK hL) ht) ?_
  refine (div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos hm hL) 2)
    (pow_le_pow_left₀ (mul_pos hm hL).le H.mean.1 2)).trans ?_
  exact le_of_eq (by field_simp; ring)

end Study.Estimates

end ProductBr
