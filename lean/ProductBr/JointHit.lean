import ProductBr.Twin

noncomputable section
open Finset
namespace ProductBr.Form

open scoped Classical
variable {K V L : Type} [Field K] [AddCommGroup V] [Module K V] [Field L] [Algebra K L]
  {μ : K} {J : Form K V} {a : L}
  {M : Type} [Field M] [Algebra K M] {b : M}

lemma order_lower (K : Type) [Field K] [Fintype K] :
    (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card

lemma code_ratio [Fintype L] [Fintype K] (μ : K) (a : L)
    [Fintype ((L ⧸ traceSpace μ a) →ₗ[K] K)] :
    Fintype.card ((L ⧸ traceSpace μ a) →ₗ[K] K) *
      ((Fintype.card K:ℝ) - 1) ≤ Fintype.card Lˣ := by
  let Z := (L ⧸ traceSpace μ a) →ₗ[K] K
  have he : (Fintype.card L : ℝ) =
      Fintype.card Z * (Fintype.card K:ℝ)^traceDegree μ a := by
    exact_mod_cast (code_size (traceSpace μ a)).symm
  have ep := order_lower K
  have hq := le_self_pow₀ (by linarith : 1 ≤ (Fintype.card K:ℝ))
    (degree_pos (μ := μ) (a := a)).ne'
  have hz : (1:ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_units,Nat.cast_sub (by exact Fintype.card_pos),Nat.cast_one,he]
  change (Fintype.card Z:ℝ) * _ ≤ _
  nlinarith

variable [Fintype V] [Fintype K] [Fintype L] [Nonempty (Sim J μ)] [NeZero (2:K)]

lemma root_upper (witt : Witt J) (ha : a ≠ 0) (gen : Generated K a) :
    (Law.uniform (Sim J μ)).pr (fun F => Root F a) ≤ 1 / (Fintype.card K - 1:ℝ) := by
  have ep := order_lower K
  have hq := le_self_pow₀ (by linarith : 1 ≤ (Fintype.card K:ℝ))
    (degree_pos (μ := μ) (a := a)).ne'
  rw [le_div_iff₀ (by linarith),mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub hq (le_refl 1)) (Law.pr_nn _ _)).trans
    (degree_hit witt ha gen)

theorem two_roots [Fintype M] (witt : Witt J) (ha : a ≠ 0) (hb : b ≠ 0)
    (ga : Generated K a) (gb : Generated K b) {t u : K}
    (ht : rootTrace μ a = algebraMap K L t) (hu : rootTrace μ b = algebraMap K M u)
    (hne : t ≠ u) :
    (Law.uniform (Sim J μ)).pr (fun F => Root F a ∧ Root F b) ≤
      1 / ((Fintype.card K:ℝ)-1)^2 := by
  let Z := (L ⧸ traceSpace μ a) →ₗ[K] K
  let Y := (M ⧸ traceSpace μ b) →ₗ[K] K
  letI : Fintype Z := linEnum K _
  letI : Fintype Y := linEnum K _
  let p := fun F : Sim J μ => Root F a ∧ Root F b
  let P := Law.uniform (Sim J μ)
  have h : Fintype.card (Lˣ × Mˣ) * P.pr p ≤ Fintype.card (Z × Y) :=
    count_frames (D := Lˣ × Mˣ) witt (fun x : L × M => (a*x.1,b*x.2))
      (Twin.W (J := J) (μ := μ) (a := a) (b := b)) Twin.inj Twin.sep
      (fun w => (w.left.code ha,w.right.code hb)) (Twin.gram ha hb ga gb) p
      (fun F => Twin.witnesses F ha hb ht hu hne)
  have ep := order_lower K
  have ep' : 0 < (Fintype.card K:ℝ)-1 := by linarith
  have e : (Fintype.card (Z × Y):ℝ) * ((Fintype.card K:ℝ)-1)^2 ≤
      Fintype.card (Lˣ × Mˣ) := by
    rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,sq,mul_mul_mul_comm]
    exact mul_le_mul (code_ratio μ a) (code_ratio μ b) (by positivity) (by positivity)
  rw [le_div_iff₀ (sq_pos_of_pos ep')]
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card (Z × Y):ℝ) by positivity)
  rw [mul_one,mul_comm (P.pr p),← mul_assoc]
  exact (mul_le_mul_of_nonneg_right e (P.pr_nn p)).trans h

end ProductBr.Form
