import ProductBr.Plane
import ProductBr.QuadraticCounts
import ProductBr.JointHit

noncomputable section
open Finset
namespace ProductBr.Form.Plane

open scoped Classical
variable {K : Type} [Field K] [Fintype K] {μ : K}

lemma invertible (hμ : μ ≠ 0) {r : Row K} (h : valid μ r) :
    Function.Bijective (mat r) := by
  have hi : Function.Injective (mat r) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply (plane K).perfect
    intro y
    have he := generates h x y
    rw [hx,Form.zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hμ
  exact ⟨hi,Finite.injective_iff_surjective.mp hi⟩

def rows (hμ : μ ≠ 0) : Sim (plane K) μ ≃ {r : Row K // valid μ r} where
  toFun F := ⟨row F,row_ok F⟩
  invFun x := ⟨LinearEquiv.ofBijective _ (invertible hμ x.property), generates x.property⟩
  left_inv F := Sim.ext (recover F)
  right_inv r := by
    apply Subtype.ext
    simp [row,mat]

lemma enumerate (hμ : μ ≠ 0) (f : K → ℝ) :
    (∑ F : Sim (plane K) μ, f (tr F)) =
      ∑ r : Row K, bit (valid μ r) * f r.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (valid μ)]
  have he : (∑ r : {r : Row K // ¬ valid μ r}, bit (valid μ r.val) * f r.val.1) = 0 :=
    sum_eq_zero fun r _ => by rw [bit_no r.property,zero_mul]
  rw [he,add_zero]
  refine Fintype.sum_equiv (rows hμ) _ _ ?_
  intro F
  rw [bit_yes (rows hμ F).property,one_mul]
  rfl

lemma cardinal (hμ : μ ≠ 0) :
    (Fintype.card (Sim (plane K) μ):ℝ) =
    (Fintype.card K:ℝ) * ((Fintype.card K:ℝ)^2-1) := by
  have h := enumerate hμ (fun _ => 1)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.sum_prod_type,
    valid,Quadratic.all_matrices hμ] using h

lemma slice (hμ : μ ≠ 0) (t : K) :
    (∑ F : Sim (plane K) μ, bit (tr F = t)) =
      (Fintype.card K:ℝ) * (Fintype.card K - 1 + Quadratic.count μ t) := by
  rw [enumerate hμ (fun z => bit (z = t)),← Quadratic.matrices]
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem t (mem_univ t)]
  · simp only [Fintype.sum_prod_type,bit_yes True.intro,mul_one,valid]
  · intro z _ hz; simp [hz]

lemma hasSim (hμ : μ ≠ 0) : Nonempty (Sim (plane K) μ) := by
  let r : Row K := (1+μ,1,0,0)
  exact ⟨(rows hμ).symm ⟨r,by simp [valid,r]⟩⟩

lemma trace_lower [Nonempty (Sim (plane K) μ)] (hμ : μ ≠ 0) (t : K) :
    1 / ((Fintype.card K:ℝ)+1) ≤
      (Law.uniform (Sim (plane K) μ)).pr (fun F => tr F = t) := by
  rw [Law.uniform_pr,← sum_bit,slice hμ,cardinal hμ]
  have h := order_lower K
  have hp : 0 < (Fintype.card K:ℝ) * ((Fintype.card K:ℝ)^2-1) :=
    mul_pos (by positivity) (by nlinarith)
  rw [div_le_div_iff₀ (by positivity) hp]
  have hn : 0 ≤ Quadratic.count μ t := sum_nonneg fun _ _ => bit_nn _
  nlinarith only [show 0 ≤ (Fintype.card K:ℝ)*((Fintype.card K:ℝ)+1)*
      Quadratic.count μ t by positivity]

end ProductBr.Form.Plane
