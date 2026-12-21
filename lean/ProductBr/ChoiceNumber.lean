import ProductBr.Assignment
import ProductBr.Fiber

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Falling

open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J] (tag : J → Label)

theorem choices (E : Type) [Fintype E] [DecidableEq E] :
    (Fintype.card E).descFactorial (Fintype.card J) ≤ Fintype.card (Choice tag E) ∧
    Fintype.card (Choice tag E) ≤ Fintype.card E ^ Fintype.card J := by
  constructor
  · rw [← Fintype.card_embedding_eq]
    exact Fintype.card_le_of_injective
      (fun f : J ↪ E => (⟨f,fun _ _ h _ => f.injective h⟩ : Choice tag E))
      (fun f g he => Function.Embedding.ext (fun i =>
        congrFun (congrArg Subtype.val he) i))
  rw [← Fintype.card_fun]
  exact Fintype.card_subtype_le _

variable {α : Type} {l : Filter α}

lemma falling_limit {n : α → ℕ} (h : Tendsto (fun i => (n i:ℝ)) l atTop) (k : ℕ) :
    Tendsto (fun i => (n i).descFactorial k / (n i:ℝ)^k) l (𝓝 1) := by
  induction k with
  | zero => simp only [Nat.descFactorial_zero,Nat.cast_one,pow_zero,div_one]; exact tendsto_const_nhds
  | succ k ih =>
    have hk := ((tendsto_const_nhds (x:=(k:ℝ))).div_atTop h).const_sub 1
    rw [sub_zero] at hk
    have he := hk.mul ih
    rw [one_mul] at he
    refine he.congr' ?_
    filter_upwards [h.eventually_ge_atTop (k:ℝ),h.eventually_gt_atTop 0] with i hi hp
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by exact_mod_cast hi),pow_succ]
    field_simp

theorem choice_limit (E : α → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (h : Tendsto (fun i => (Fintype.card (E i):ℝ)) l atTop) :
    Tendsto (fun i => Fintype.card (Choice tag (E i)) /
      (Fintype.card (E i):ℝ)^Fintype.card J) l (𝓝 1) := by
  refine squeeze_one (falling_limit h (Fintype.card J)) tendsto_const_nhds ?_
  filter_upwards [h.eventually_gt_atTop 0] with i hi
  have h1 := choices tag (E i)
  rw [div_le_one (by positivity)]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h1.1) (by positivity),
    by exact_mod_cast h1.2⟩

theorem choice_sum {E : α → Type} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {f : ∀ i, Choice tag (E i) → ℝ} {a : ℝ}
    (hm : Tendsto (fun i => (Fintype.card (E i):ℝ)) l atTop)
    (hf : Tendsto (fun p => (Fintype.card (E p.1):ℝ)^Fintype.card J * f p.1 p.2)
      (fiber l (fun i => Choice tag (E i))) (𝓝 a)) :
    Tendsto (fun i => ∑ j, f i j) l (𝓝 a) :=
  fiber_sum (J:=fun i => Choice tag (E i)) (s:=fun i => (Fintype.card (E i):ℝ)^Fintype.card J)
    (f:=f) ((hm.eventually_gt_atTop 0).mono fun _ hi => pow_pos hi (Fintype.card J))
    (choice_limit tag E hm) hf

end ProductBr.Falling
