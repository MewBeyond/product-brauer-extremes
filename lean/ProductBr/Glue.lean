import Mathlib.Algebra.BigOperators.Field
import ProductBr.Joint

noncomputable section
open Finset
namespace ProductBr.Joint

variable {Ω Λ Γ : Type} [Fintype Ω] [Fintype Λ] [Fintype Γ]
  {P : Law Ω} {D : Law Λ} {G : Law Γ}

variable (J : Joint P D) (K : Joint D G)

lemma zero_col (y : Λ) (hy : D.w y = 0) (x : Ω) : J.dist.w (x,y) = 0 := by
  refine le_antisymm ?_ (J.dist.nn _)
  rw [← hy,← J.cols]
  exact single_le_sum (f:=fun a => J.dist.w (a,y)) (fun i _ => J.dist.nn _) (mem_univ _)

lemma zero_row (x : Ω) (hx : P.w x = 0) (y : Λ) : J.dist.w (x,y) = 0 := by
  refine le_antisymm ?_ (J.dist.nn _)
  rw [← hx,← J.rows]
  exact single_le_sum (f:=fun b => J.dist.w (x,b)) (fun i _ => J.dist.nn _) (mem_univ _)

def bridge (x : Ω) (y : Λ) (z : Γ) := J.dist.w (x,y) * K.dist.w (y,z) / D.w y

lemma bridge_nn (x : Ω) (y : Λ) (z : Γ) : 0 ≤ J.bridge K x y z :=
  div_nonneg (mul_nonneg (J.dist.nn _) (K.dist.nn _)) (D.nn _)

lemma sum_z (x : Ω) (y : Λ) : ∑ z, J.bridge K x y z = J.dist.w (x,y) := by
  simp only [bridge,← sum_div,← mul_sum,K.rows]
  by_cases he : D.w y = 0
  · simp [he,J.zero_col y he]
  rw [mul_div_cancel_right₀ _ he]

lemma sum_x (y : Λ) (z : Γ) : ∑ x, J.bridge K x y z = K.dist.w (y,z) := by
  simp only [bridge,← sum_div,← sum_mul,J.cols]
  by_cases he : D.w y = 0
  · simp [he,K.zero_row y he]
  rw [mul_div_cancel_left₀ _ he]

def paste : Joint P G :=
  ofWeights P G (fun x z => ∑ y, J.bridge K x y z)
    (fun _ _ => sum_nonneg fun _ _ => J.bridge_nn K _ _ _)
    (fun x => by rw [sum_comm]; simp only [sum_z,J.rows])
    (fun z => by rw [sum_comm]; simp only [sum_x,K.cols])

theorem paste_error {A : Ω → Λ → Prop} {B : Λ → Γ → Prop} {H : Ω → Γ → Prop}
    (t : ∀ x y z, A x y → B y z → H x z) :
    (J.paste K).dist.pr (fun w => ¬ H w.1 w.2) ≤
      J.dist.pr (fun w => ¬ A w.1 w.2) + K.dist.pr (fun w => ¬ B w.1 w.2) := by
  have he : ∀ x y z, J.bridge K x y z * bit (¬ H x z) ≤
      J.bridge K x y z * bit (¬ A x y) + J.bridge K x y z * bit (¬ B y z) := by
    intro x y z
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((bit_mono (fun hn =>
      or_iff_not_imp_left.mpr (fun ha hb => hn (t x y z (not_not.mp ha) hb)))).trans
      (bit_or_le _ _)) (J.bridge_nn K x y z)
  have hh := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ)
    (fun y _ => sum_le_sum (s:=univ) (fun z _ => he x y z)))
  simp only [Law.pr,Law.E,Fintype.sum_prod_type,paste,ofWeights,sum_mul]
  simp only [sum_add_distrib] at hh
  refine le_trans ?_ (hh.trans_eq ?_)
  · exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)
  congr 1
  · simp_rw [← sum_mul,J.sum_z K]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul,J.sum_x K]

end ProductBr.Joint
