import ProductBr.Symplectic

noncomputable section
open Finset
namespace ProductBr

open scoped Classical

lemma uniform_permute {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (e : Ω ≃ Ω) (A B : Ω → Prop) (h : ∀ x, A x ↔ B (e x)) :
    (Law.uniform Ω).pr A = (Law.uniform Ω).pr B := by
  unfold Law.pr Law.E
  exact Fintype.sum_equiv e _ _ (fun x =>
    congrArg ((Fintype.card Ω : ℝ)⁻¹ * ·) (congrArg bit (propext (h x))))

lemma disjoint_tests {Ω I : Type} [Fintype Ω] (P : Law Ω) (s : Finset I)
    (A : I → Ω → Prop) (h : ∀ i ∈ s, ∀ j ∈ s, ∀ x, A i x → A j x → i = j) :
    (∑ i ∈ s, P.pr (A i)) ≤ 1 := by
  unfold Law.pr
  rw [← P.sum s (fun i x => bit (A i x))]
  refine P.upper fun x => ?_
  rw [sum_bit]
  have he : (s.filter (fun i => A i x)).card ≤ 1 :=
    card_le_one.mpr (fun i hi j hj =>
      h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 x (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  exact_mod_cast he

/-- Transport every successful labeling to a fixed target in its fiber. -/
lemma orbit_bound {Ω I Z : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [Fintype Z]
    (code : I → Z) (R : I → I → Ω → Prop)
    (trans : ∀ i j, code i = code j →
      ∃ e : Ω ≃ Ω, ∀ x, R i i x ↔ R i j (e x))
    (sep : ∀ i j k x, R i k x → R j k x → i = j) :
    (∑ i, (Law.uniform Ω).pr (R i i)) ≤ Fintype.card Z := by
  let P := Law.uniform Ω
  rw [← sum_fiberwise univ code (fun i => P.pr (R i i))]
  have b : ∀ z : Z, (∑ i with code i = z, P.pr (R i i)) ≤ 1 := by
    intro z
    by_cases hz : ∃ j, code j = z
    · obtain ⟨j,hj⟩ := hz
      refine le_trans ?_ (disjoint_tests P (univ.filter (fun i => code i = z))
        (fun i => R i j) (fun i _ i' _ => sep i i' j))
      refine le_of_eq (sum_congr rfl ?_)
      intro i hi
      obtain ⟨e,he⟩ := trans i j ((mem_filter.mp hi).2.trans hj.symm)
      exact uniform_permute e _ _ he
    push_neg at hz
    simp [hz]
  simpa using sum_le_sum (s := univ) (fun z _ => b z)

lemma witness_count {Ω I U : Type} [Fintype Ω] [Fintype I] [Fintype U]
    (P : Law Ω) (p : Ω → Prop) (R : I → Ω → Prop)
    (lift : ∀ a, p a → ∃ f : U → I, Function.Injective f ∧ ∀ u, R (f u) a) :
    Fintype.card U * P.pr p ≤ ∑ i, P.pr (R i) := by
  unfold Law.pr
  rw [← P.mul,← P.sum univ (fun i x => bit (R i x))]
  refine P.mono fun x => ?_
  rw [sum_bit]
  by_cases h : p x
  · rw [bit_yes h,mul_one]
    obtain ⟨f,hf,hocc⟩ := lift x h
    rw [← Fintype.card_coe]
    exact_mod_cast Fintype.card_le_of_injective
      (fun u => (⟨f u,mem_filter.mpr ⟨mem_univ _,hocc u⟩⟩ :
        {i // i ∈ univ.filter (fun i => R i x)}))
      (fun _ _ h => hf (congrArg Subtype.val h))
  rw [bit_no h,mul_zero]; positivity

namespace Form
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V] {μ : K}
  {J : Form K V} [Nonempty (Sim J μ)]

theorem count_frames {U I Z D : Type} [AddCommGroup U] [Module K U]
    [Fintype I] [Fintype Z] [Fintype D]
    (witt : Witt J) (C : U → U) (W : I → U →ₗ[K] V) (hW : Function.Injective W)
    (hw : ∀ i, Function.Injective (W i)) (code : I → Z)
    (gram : ∀ i j, code i = code j → ∀ x y, J.B (W i x) (W i y) = J.B (W j x) (W j y))
    (p : Sim J μ → Prop) (lift : ∀ a, p a →
      ∃ f : D → I, Function.Injective f ∧ ∀ d x, a.e (W (f d) x) = W (f d) (C x)) :
    Fintype.card D * (Law.uniform (Sim J μ)).pr p ≤ Fintype.card Z := by
  let R := fun i j (a : Sim J μ) => ∀ x, a.e (W i x) = W j (C x)
  refine (witness_count (Law.uniform _) p (fun i => R i i) lift).trans
    (orbit_bound code R ?_ ?_)
  · intro i j h
    obtain ⟨g,hg⟩ := witt _ _ (hw i) (hw j) (gram i j h)
    refine ⟨shift g,fun a => forall_congr' fun x => ?_⟩
    change a.e (W i x) = _ ↔ g.e (a.e (W i x)) = W j (C x)
    rw [← hg (C x),g.e.injective.eq_iff]
  · intro i j k a h h'
    apply hW
    exact LinearMap.ext (fun x => a.e.injective ((h x).trans (h' x).symm))

end Form

end ProductBr
