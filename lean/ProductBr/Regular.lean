import ProductBr.Profile

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ : K} [Fintype V] [Fintype K]
variable [NeZero (2:K)] [Nonempty (Sim J μ)] [Nonempty (Sim J.plusPlane μ)]

lemma bounds_single {x q : ℝ} (hq : 3 ≤ q)
    (hu : x ≤ 1/(q-1)) (hl : (1-1/(q-1))/(q+1) ≤ x) :
    x ≤ 2/q ∧ |x - 1/q| ≤ 4/q^2 := by
  have hp : 0 < q := by linarith
  have hn : 0 < q-1 := by linarith
  have ht : 0 < q+1 := by linarith
  constructor
  · refine hu.trans ?_
    rw [div_le_div_iff₀ hn hp]
    linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    refine le_trans ?_ hl
    field_simp
    nlinarith
  rw [sub_le_iff_le_add]
  refine hu.trans ?_
  field_simp
  nlinarith

theorem regular (w : Witt J) (w' : Witt J.plusPlane) (hμ : μ ≠ 0)
    (hq : 3 ≤ (Fintype.card K : ℝ)) {d : ℝ} (hd : 1 ≤ d)
    (dim : (Module.finrank K ((K × K) × V) : ℝ) ≤ d) :
    Profile.Regular (Law.uniform (Sim J.plusPlane μ)) profile (Fintype.card K) d := by
  have hs := fun t => bounds_single hq (single_target w' hμ t) (plane_lower w hμ t)
  refine ⟨hq,hd,fun F => ⟨(Nat.cast_le.mpr (linear_card F)).trans dim,
    (Nat.cast_le.mpr (high_card F)).trans dim⟩,?_,?_,?_,high_target w' hq⟩
  · intro t; simpa only [profile,in_linear] using (hs t).1
  · intro t; simpa only [profile,in_linear] using (hs t).2
  intro t u h
  simp only [profile,in_linear]
  refine (two_targets w' hμ h).trans ?_
  generalize (Fintype.card K : ℝ) = q at *
  have hn : 0 < q - 1 := by linarith only [hq]
  have hp : 0 < q := by linarith only [hq]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hq]

end ProductBr.Form
