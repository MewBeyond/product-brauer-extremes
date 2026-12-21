import ProductBr.Tails

noncomputable section
open Finset Real ProductBr.Window
namespace ProductBr

namespace Window

def radius (d F : ℕ) (C : ℝ) (u : ℕ) := loss d F C u + u
def payment (Q d : ℕ) (k C : ℝ) (u : ℕ) :=
  k * zeroPrice Q d C + price Q C u + Poi.penalty k (20*(d:ℝ)^2) u
def mean (Q F : ℕ) (C : ℝ) (u : ℕ) (rho : ℝ) :=
  ∑ i, rho / (primes Q F C u).norm i

lemma mean_estimate {Q F u : ℕ} {C rho : ℝ} (hw : Valid Q F C u) (hr : 1/2 ≤ rho ∧ rho ≤ 1) :
    |mean Q F C u rho - rho * log (length Q C u)| ≤ omitTo F C + 12 := by
  have h := (primes Q F C u).reciprocal hw.nonempty upper (covers Q F C u)
  simp only [mean,div_eq_mul_inv,← mul_sum,← mul_sub,abs_mul,
    abs_of_nonneg (show 0 ≤ rho by linarith [hr.1])]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans h

end Window

namespace Study

variable {d F : ℕ} (S : Study d F)
variable {C : ℝ} {u h : ℕ}

variable {κ : Type} [Fintype κ] [DecidableEq κ] {rho : ℝ} (B : Columns κ S.E rho)

theorem sandwich (hw : Valid S.Q F C u) (geo : S.Level h C) (hh : 2 ≤ h)
    (hn : 2 * Fintype.card κ ≤ h) (hk : 4*Fintype.card κ*(d:ℝ) ≤ C)
    (hr : 1/2 ≤ rho ∧ rho ≤ 1) (b : κ → Bool) (t : κ → ℝ) :
    (∏ j, tail (mean S.Q F C u rho) (b j) (t j + radius d F C u)) -
        payment S.Q d (Fintype.card κ) C u ≤
      S.P.pr (fun x => exceed b t (S.values B x)) ∧
      S.P.pr (fun x => exceed b t (S.values B x)) ≤
      (∏ j, tail (mean S.Q F C u rho) (b j) (t j - radius d F C u)) +
        payment S.Q d (Fintype.card κ) C u := by
  let A := radius d F C u
  let N := ⌈∑ i, (|t i|+|A|)⌉₊
  have ht : ∀ i, |t i|+|A| ≤ N := fun i =>
    (single_le_sum (f:=fun j => |t j|+|A|) (fun _ _ => by positivity) (mem_univ i)).trans
      (Nat.le_ceil _)
  have hp := S.reference_pattern B (C:=C) (u:=u) hr
  have hj := (S.coupled B hw geo hh hn hk).chain
    (Poi.coupled_grid (u:=(u:ℝ)) N hp (by positivity) (by linarith [hw.hu]))
  have hu := hj.upper b t
  have hl := hj.lower b t
  erw [Poi.grid_tail (fun i => (hp i).main) N b _ (fun i => (abs_sub _ _).trans (ht i))] at hu
  erw [Poi.grid_tail (fun i => (hp i).main) N b _ (fun i => (abs_add_le _ _).trans (ht i))] at hl
  exact ⟨hl,hu⟩

end Study

end ProductBr
