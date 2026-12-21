import ProductBr.LocalGraph
import ProductBr.Pattern

noncomputable section
open Finset
namespace ProductBr

open scoped Classical

/-- A table may contain totals, or the two colors. It cannot list a total
and one of its constituent colors in the same experiment. -/
structure Columns (κ E : Type) (r : ℝ) where
  edge : κ → E
  kind : κ → Label
  density_eq (i : κ) : density (kind i) = r
  unique (i j : κ) : edge i = edge j → kind i = kind j → i = j

namespace Pairing

variable {V E : Type} [DecidableEq V] (G : Pairing V E)
variable {K : Type} [Field K] {Ω : V → Type} {μ : K} {q d : ℝ}
  (F : ∀ v, Ω v → Profile K)
variable {κ : Type} [Fintype κ] {rho : ℝ} (B : Columns κ E rho)

def mask (μ : K) (x : ∀ v, Ω v) : Finset κ :=
  univ.filter fun i => G.event F μ (B.kind i) (B.edge i) x

omit [DecidableEq V] in
@[simp] lemma mem_mask (μ : K) (x : ∀ v, Ω v) (i : κ) :
    i ∈ G.mask F B μ x ↔ G.event F μ (B.kind i) (B.edge i) x := by simp [mask]

variable [Fintype V] [∀ v, Fintype (Ω v)] {D : ∀ v, Law (Ω v)}

lemma mask_rate (h : ∀ v, Profile.Regular (D v) (F v) q d)
    (hd : 1 ≤ d) (hq : 0 < q) (μ : K) :
    ((Law.family D).map (G.mask F B μ)).pr (· ≠ ∅) ≤ 4*Fintype.card κ*d/q := by
  have hd' := zero_le_one.trans hd
  rw [show 4*Fintype.card κ*d/q = (Fintype.card κ : ℝ)*(4*d/q) by ring]
  refine active_bound _ (by positivity) fun i => ?_
  rw [Law.map_pr]; simp only [mem_mask]
  exact G.hit_bound F h _ _ _

theorem mask_pattern [Fintype K] [NeZero (2:K)] (h : ∀ v, Profile.Regular (D v) (F v) q d)
    (hr : 1/2 ≤ rho ∧ rho ≤ 1) (hq : 3 ≤ q) (he : (Fintype.card K:ℝ) = q)
    (hμ : μ ≠ 0) :
    Pattern ((Law.family D).map (G.mask F B μ)) q (rho/q) (20*d^2) := by
  have hp : 0 < q := by linarith
  refine ⟨by linarith,div_nonneg (by linarith [hr.1]) hp.le,
    div_le_div_of_nonneg_right hr.2 hp.le,by positivity,?_,?_⟩
  · intro i
    rw [Law.map_pr]
    simp only [mem_mask]
    simpa only [B.density_eq] using G.density_bound F he hμ h (B.kind i) (B.edge i)
  intro i j hij
  rw [Law.map_pr]
  simp only [mem_mask]
  by_cases e : B.edge i = B.edge j
  · have hn : B.kind i ≠ B.kind j := fun hh => hij (B.unique _ _ e hh)
    have hl : density (B.kind i) = density (B.kind j) := by rw [B.density_eq,B.density_eq]
    rw [e]
    cases hi : B.kind i <;> cases hj : B.kind j <;>
      simp only [hi,hj,density] at hn hl
    · exact (hn rfl).elim
    · norm_num at hl
    · norm_num at hl
    exact G.marks F h (fun ht => hn (congrArg some ht)) μ _
  exact G.adjacent F h e _ _ _

end Pairing

end ProductBr
