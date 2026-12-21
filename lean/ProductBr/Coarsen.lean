import ProductBr.Poisson

noncomputable section
open Finset Real
namespace ProductBr.Poi

open scoped Classical

variable {r : ℝ} {Ω : Type} [Fintype Ω]

def push (hr : 0 ≤ r) (f : ℕ → Ω) : Law Ω where
  w i := pr r fun k => f k = i
  nn i := pr_nn hr _
  total := by
    simp only [pr]
    rw [← Summable.tsum_finsetSum (f:=fun i k => mass r k * bit (f k = i))
      (s:=univ) (fun i _ => restricted hr _)]
    simp only [← mul_sum]
    have h : ∀ k, (∑ i, bit (f k = i)) = 1 := fun _ => by simp [bit]
    simp only [h,mul_one,(total r).tsum_eq]

theorem push_E (hr : 0 ≤ r) (f : ℕ → Ω) (g : Ω → ℝ) :
    HasSum (fun k => mass r k * g (f k)) ((push hr f).E g) := by
  let h := fun i k => mass r k * bit (f k = i) * g i
  have hh : ∀ i ∈ univ, Summable (h i) :=
    fun i _ => (restricted hr (fun k => f k = i)).mul_right _
  have he : (fun k => mass r k * g (f k)) = fun k => ∑ i, h i k := by
    funext k
    simp [h,bit]
  rw [he]
  have ht := summable_sum hh
  convert ht.hasSum using 1
  rw [Summable.tsum_finsetSum hh]
  exact sum_congr rfl fun i _ => (tsum_mul_right (a:=g i)).symm

lemma push_pr (hr : 0 ≤ r) (f : ℕ → Ω) (A : Ω → Prop) :
    (push hr f).pr A = pr r (fun k => A (f k)) :=
  (push_E hr f (fun i => bit (A i))).tsum_eq.symm

abbrev Cap (N : ℕ) := Fin (N+3)

def cap (N k : ℕ) : Cap N := ⟨min k (N+2),Nat.lt_succ_of_le (min_le_right _ _)⟩

def censored (N : ℕ) (hr : 0 ≤ r) : Law (Cap N) := push hr (cap N)

lemma weight (N : ℕ) (hr : 0 ≤ r) (j : Cap N) (hj : j.val < N+2) :
    (censored N hr).w j = mass r j.val := by
  change pr r (fun k => cap N k = j) = _
  have h : (fun k => cap N k = j) = (· = j.val) := by
    funext k; apply propext; rw [Fin.ext_iff]
    change min k (N+2) = _ ↔ _; omega
  rw [h,atom]

lemma cap_mgf (N : ℕ) (hr : 0 ≤ r) {s : ℝ} (hs : 0 ≤ s) :
    (censored N hr).E (fun j => exp (s*j.val)) ≤ exp (r*(exp s-1)) := by
  have h := push_E hr (cap N) (fun j => exp (s*j.val))
  refine hasSum_le ?_ h (mgf r s)
  intro i
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) hs)) (nn hr i)

end ProductBr.Poi
