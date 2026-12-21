import ProductBr.FrameCode

noncomputable section
open Finset
namespace ProductBr.Form

open scoped Classical

variable {K V L : Type} [Field K] [AddCommGroup V] [Module K V] [Field L] [Algebra K L]
  {μ : K} {J : Form K V} {a : L}

/-- The simple module of multiplication by the selected Frobenius root occurs. -/
def Root (F : Sim J μ) (a : L) :=
  ∃ w : L →ₗ[K] V, Function.Injective w ∧ ∀ x, F.e (w x) = w (a*x)

lemma root_frame {F : Sim J μ} (h : Root F a) :
    ∃ w : Frame J μ a, ∀ x, F.e (w.w x) = w.w (a*x) := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨⟨w,hw,fun x y => by rw [← he,← he,F.sim]⟩,he⟩

namespace Frame
def scale (f : Frame J μ a) (c : Lˣ) : Frame J μ a where
  w := f.w.comp (LinearMap.mul K L (c:L))
  emb := f.emb.comp (show Function.Injective (fun x => (c:L)*x) from
    mul_right_injective₀ c.ne_zero)
  compat x y := by
    change J.B (f.w (c.val * (a*x))) (f.w (c.val * (a*y))) = _
    rw [mul_left_comm c.val a,mul_left_comm c.val a]
    exact f.compat _ _

lemma scale_inj (f : Frame J μ a) : Function.Injective f.scale := by
  intro u v h
  have h1 := congrArg (fun z : Frame J μ a => z.w 1) h
  apply Units.ext
  change f.w ((u:L)*1) = f.w ((v:L)*1) at h1
  simpa using f.emb h1

lemma scale_eq {F : Sim J μ} (f : Frame J μ a)
    (h : ∀ x, F.e (f.w x) = f.w (a*x)) (c : Lˣ) (x : L) :
    F.e ((f.scale c).w x) = (f.scale c).w (a*x) := by
  change F.e (f.w (c.val*x)) = f.w (c.val*(a*x))
  rw [h,mul_left_comm c.val a]
end Frame

lemma root_twist {F : Sim J μ} (h : Root F a) (g : Sim J 1) : Root (twist F g) a := by
  obtain ⟨w,hw,hh⟩ := h
  refine ⟨g.e.toLinearMap.comp w,g.e.injective.comp hw,fun x => ?_⟩
  simp [twist,hh]

variable [Fintype V] [Fintype K] [Fintype L] [Nonempty (Sim J μ)] [NeZero (2:K)]

theorem degree_hit (witt : Witt J) (ha : a ≠ 0) (gen : Generated K a) :
    ((Fintype.card K:ℝ)^traceDegree μ a-1) *
      (Law.uniform (Sim J μ)).pr (fun F => Root F a) ≤ 1 := by
  let U := traceSpace μ a
  let Z := (L ⧸ U) →ₗ[K] K
  letI : Fintype Z := linEnum K _
  have he : (Fintype.card L : ℝ) =
      Fintype.card Z * (Fintype.card K:ℝ)^traceDegree μ a := by
    exact_mod_cast (code_size U).symm
  have hf : Fintype.card Lˣ * (Law.uniform (Sim J μ)).pr (fun F => Root F a) ≤
      Fintype.card Z := by
    refine count_frames (D := Lˣ) witt (fun x => a*x)
      (Frame.w (J := J) (μ := μ) (a := a)) (fun _ _ => Frame.ext)
      Frame.emb (fun w => (w.code ha : Z)) (Frame.gram ha gen) _ ?_
    intro F h
    obtain ⟨w,hw⟩ := root_frame h
    exact ⟨w.scale,w.scale_inj,w.scale_eq hw⟩
  have hz : (1:ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hp := (Law.uniform (Sim J μ)).pr_nn (fun F => Root F a)
  have hs : (1:ℕ) ≤ Fintype.card L := Fintype.card_pos
  rw [Fintype.card_units,Nat.cast_sub hs,Nat.cast_one,he] at hf
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Z:ℝ) by linarith)
  nlinarith only [hf,mul_nonneg (sub_nonneg.mpr hz) hp]

end ProductBr.Form
