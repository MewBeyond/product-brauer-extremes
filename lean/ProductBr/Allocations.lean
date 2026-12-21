import ProductBr.ChoiceNumber

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Falling

open scoped Classical

variable {α : Type} {l : Filter α} {Ω : α → Type} [∀ i, Fintype (Ω i)]
  {κ : Type} [Fintype κ] [DecidableEq κ]
  {P : ∀ i, Law (Ω i)} {D : ∀ i, Ω i → κ → ℕ} {v : κ → ℝ}
variable {E : α → Type} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
  (tag : κ → Label) (B : ∀ i, Ω i → κ → E i → Prop)

theorem allocation
    (hm : Tendsto (fun i => (Fintype.card (E i):ℝ)) l atTop)
    (hd : ∀ᶠ i in l, ∀ x, Distinct tag (B i x))
    (hf : ∀ d : κ → ℕ, Tendsto (fun f =>
       (Fintype.card (E f.1):ℝ)^Fintype.card (Slots d) *
       (P f.1).pr (fun x => ∀ j, B f.1 x j.1 (f.2.val j)))
       (fiber l (fun i => plan tag (E:=E i) d))
       (𝓝 (∏ j : Slots d, v j.1))) :
    Mixed l P (fun i x => tally (B i x)) v := by
  intro d
  have he : (∏ j : Slots d, v j.1) = ∏ j, v j ^ d j := by
    rw [Fintype.prod_sigma]; simp
  rw [← he]
  have hy := choice_sum (fun j : Slots d => tag j.1) (E:=E) (l:=l) (a:=∏ j : Slots d, v j.1)
    (f:=fun i (f : plan tag (E:=E i) d) => (P i).pr fun x => ∀ j : Slots d, B i x j.1 (f.val j)) hm
  have hs := hy (hf d)
  refine hs.congr' ?_
  filter_upwards [hd] with i hi
  exact (mixed_count tag d (P i) (B i) hi).symm

end ProductBr.Falling
