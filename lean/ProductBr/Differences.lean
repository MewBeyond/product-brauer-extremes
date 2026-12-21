import ProductBr.Regime

noncomputable section
open Finset Filter Topology
namespace ProductBr.Extreme

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
lemma bit_all (A : κ → Prop) : bit (∀ j, A j) = ∏ j, bit (A j) := by
  simpa only [mem_univ,forall_const] using bit_prod univ A

lemma choice_expansion (c a : κ → Bool → ℝ) :
    (∏ j, ∑ b, c j b * a j b) =
    ∑ f : κ → Bool, (∏ j, c j (f j)) * ∏ j, a j (f j) := by
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

theorem expand_bins {Ω : Type} [Fintype Ω] (P : Law Ω)
    (c : κ → Bool → ℝ) (A : Ω → κ → Bool → Prop) (B : Ω → κ → Prop)
    (h : ∀ x j, bit (B x j) = ∑ b, c j b * bit (A x j b)) :
    P.pr (fun x => ∀ j, B x j) =
    ∑ f : κ → Bool, (∏ j, c j (f j)) * P.pr (fun x => ∀ j, A x j (f j)) := by
  simp only [Law.pr,← Law.mul,← Law.sum]
  refine P.cong fun x => ?_
  simp only [bit_all,h]
  exact choice_expansion c fun j b => bit (A x j b)

theorem differences {α : Type} {l : Filter α} {Ω : α → Type} [∀ i, Fintype (Ω i)]
    (P : ∀ i, Law (Ω i)) (s : α → ℝ) (c v : κ → Bool → ℝ)
    (A : ∀ i, Ω i → κ → Bool → Prop) (B : ∀ i, Ω i → κ → Prop)
    (h : ∀ᶠ i in l, ∀ x j, bit (B i x j) = ∑ b, c j b * bit (A i x j b))
    (ht : ∀ f : κ → Bool, Tendsto (fun i => s i * (P i).pr (fun x => ∀ j, A i x j (f j)))
      l (𝓝 (∏ j, v j (f j)))) :
    Tendsto (fun i => s i * (P i).pr (fun x => ∀ j, B i x j)) l
      (𝓝 (∏ j, ∑ b, c j b * v j b)) := by
  rw [choice_expansion]
  refine (tendsto_finset_sum univ (fun f _ => (ht f).const_mul (∏ j, c j (f j)))).congr' ?_
  filter_upwards [h] with i hi
  rw [expand_bins (P i) c (A i) (B i) hi,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end ProductBr.Extreme
