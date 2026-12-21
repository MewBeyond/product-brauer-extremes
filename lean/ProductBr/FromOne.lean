import ProductBr.Transposition

noncomputable section
open Real Finset Filter Topology
namespace ProductBr

theorem Study.OneVertex.level {d F : ℕ} {S : Study d F} {C : ℝ}
    (H : S.OneVertex C) (hc : 0 ≤ C) (h : ℕ) : S.Level h ((h+1)*C) := by
  intro J _ _ L a s t ht f hr hb
  refine (S.multi_vertex L a s t f hr H hb).trans ?_
  have hk : (t.card:ℝ) ≤ (h:ℝ)+1 :=
    (Nat.cast_le.mpr ht).trans (by linarith)
  rw [Study.remainder,Study.remainder,← mul_assoc,← mul_assoc]
  refine mul_le_mul ?_ ?_ (exp_pos _).le (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) (exp_pos _).le
  exact exp_le_exp.mpr (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hc (by simp)) (L.cost_pos i).le)

/-- One common squarefree-level estimate for each single vertex suffices
for all fixed column dimensions and every graph size. -/
theorem from_one {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F}
    (grow : Tendsto (fun i => (S i).Q) l atTop) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ i in l, (S i).OneVertex C) : Regime l S :=
  ⟨grow,fun k => ⟨(k+1)*C,by positivity,h.mono fun _ he => he.level hc k⟩⟩

end ProductBr
