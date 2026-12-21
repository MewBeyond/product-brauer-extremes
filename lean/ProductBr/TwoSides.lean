import ProductBr.Rare

noncomputable section
open Real Filter Topology
namespace ProductBr

variable {α : Type} {l : Filter α} {Ω : α → Type} [∀ i, Fintype (Ω i)]
  {P : ∀ i, Law (Ω i)} {A : ∀ i, Ω i → Prop}

/-- Events which become impossible may be discarded. -/
lemma impossible (h : ∀ᶠ i in l, ∀ x, ¬ A i x) : Rare l P A := by
  refine rare_of_bound (tendsto_const_nhds (x:=(0:ℝ))) ?_
  filter_upwards [h] with i hi
  exact (P i).upper fun x => (bit_no (hi x)).le

lemma ProbLimit.of_rare {f : ∀ i, Ω i → ℝ} {a : ℝ}
    (hl : ∀ y, y < a → Rare l P (fun i x => f i x ≤ y))
    (hu : ∀ y, a < y → Rare l P (fun i x => y ≤ f i x)) :
    ProbLimit l P f a := by
  intro ε hε
  refine ((hl (a-ε) (by linarith)).or (hu (a+ε) (by linarith))).mono (.of_forall ?_)
  intro i x hx
  rcases le_abs.mp hx with h|h
  · exact Or.inr (by linarith)
  exact Or.inl (by linarith)

lemma ProbLimit.proportion {f : ∀ i, Ω i → ℝ} {a : ℝ} (h : ProbLimit l P f a)
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun i => (P i).pr (fun x => |f i x-a| < ε)) l (𝓝 1) := by
  simpa only [not_le] using (h ε he).negate

end ProductBr
