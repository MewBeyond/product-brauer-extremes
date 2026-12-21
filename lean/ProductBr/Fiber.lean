import ProductBr.Regime

noncomputable section
open Finset Filter Topology
namespace ProductBr

/-- Pull a limit back to all possible auxiliary choices, with no hypothesis
that a choice exists for each index. -/
def fiber {α : Type} (l : Filter α) (J : α → Type) : Filter (Σ i, J i) :=
  comap Sigma.fst l

variable {α : Type} {l : Filter α} {J : α → Type}

lemma fiber_proj (l : Filter α) (J : α → Type) : Tendsto Sigma.fst (fiber l J) l :=
  tendsto_comap

lemma fiber_all {p : ∀ i, J i → Prop} :
    (∀ᶠ a in fiber l J, p a.1 a.2) ↔ ∀ᶠ i in l, ∀ x, p i x := by
  rw [fiber,eventually_comap]
  refine eventually_congr (Eventually.of_forall fun i => ⟨fun h x => h ⟨i,x⟩ rfl,?_⟩)
  rintro h ⟨j,x⟩ rfl
  exact h x

lemma fiber_sum [∀ i, Fintype (J i)] {s : α → ℝ} {f : ∀ i, J i → ℝ} {a : ℝ}
    (hp : ∀ᶠ i in l, 0 < s i)
    (hs : Tendsto (fun i => Fintype.card (J i) / s i) l (𝓝 1))
    (hf : Tendsto (fun p => s p.1 * f p.1 p.2) (fiber l J) (𝓝 a)) :
    Tendsto (fun i => ∑ j, f i j) l (𝓝 a) := by
  have h (y : ℝ) : Tendsto (fun i => (Fintype.card (J i) : ℝ)*(y/s i)) l (𝓝 y) := by
    have hh := hs.mul_const y
    rw [one_mul] at hh
    exact hh.congr fun _ => by ring
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨y,hxy,hya⟩ := exists_between hx
    have hh : ∀ᶠ i in l, ∀ j, y < s i*f i j :=
      fiber_all.mp (hf.eventually (lt_mem_nhds hya))
    filter_upwards [hp,hh,(h y).eventually (lt_mem_nhds hxy)] with i hi hj hk
    refine hk.trans_le ?_
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum
      (s:=univ) (fun j _ => (div_le_iff₀' hi).mpr (hj j).le)
  intro x hx
  obtain ⟨y,hay,hyx⟩ := exists_between hx
  have hh : ∀ᶠ i in l, ∀ j, s i*f i j < y := fiber_all.mp (hf.eventually_lt_const hay)
  filter_upwards [hp,hh,(h y).eventually_lt_const hyx] with i hi hj hk
  refine lt_of_le_of_lt ?_ hk
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum
    (s:=univ) (fun j _ => (le_div_iff₀' hi).mpr (hj j).le)

end ProductBr
