import ProductBr.Coefficient

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Falling

def Mixed {α : Type} (l : Filter α) {Ω : α → Type} [∀ i, Fintype (Ω i)]
    {κ : Type} [Fintype κ] (P : ∀ i, Law (Ω i)) (D : ∀ i, Ω i → κ → ℕ) (v : κ → ℝ) : Prop :=
  ∀ d : κ → ℕ, Tendsto (fun i => (P i).E fun x =>
    ∏ j, ((D i x j).descFactorial (d j) : ℝ)) l (𝓝 (∏ j, v j ^ d j))

variable {α : Type} {l : Filter α} {Ω : α → Type} [∀ i, Fintype (Ω i)]
  {κ : Type} [Fintype κ] [DecidableEq κ]
  {P : ∀ i, Law (Ω i)} {D : ∀ i, Ω i → κ → ℕ} {v : κ → ℝ}

lemma probe_expansion (h d n : κ → ℕ) :
    (∏ j, probe (h j) (d j) (n j)) = ∑ t : ∀ j, Fin (h j+1),
      (∏ j, coef (d j) (t j)) * ∏ j, ((n j).descFactorial (d j+t j) : ℝ) := by
  simp only [expand,sum_range,Fintype.prod_sum,prod_mul_distrib]

lemma mass_expansion (h d : κ → ℕ) (w : κ → ℝ) :
    (∏ j, approxMass (h j) (d j) (w j)) = ∑ t : ∀ j, Fin (h j+1),
      (∏ j, coef (d j) (t j)) * ∏ j, w j ^ (d j+(t j:ℕ)) := by
  simp only [approxMass,sum_range,Fintype.prod_sum,prod_mul_distrib]

theorem Mixed.test (H : Mixed l P D v) (h d : κ → ℕ) :
    Tendsto (fun i => (P i).E fun x => ∏ j, probe (h j) (d j) (D i x j)) l
      (𝓝 (∏ j, approxMass (h j) (d j) (v j))) := by
  rw [mass_expansion]
  refine (tendsto_finset_sum univ (fun (t : ∀ j, Fin (h j+1)) _ =>
    (H fun j => d j+t j).const_mul (∏ j, coef (d j) (t j)))).congr fun i => ?_
  simp only [probe_expansion,← Law.mul,← Law.sum]

end ProductBr.Falling
