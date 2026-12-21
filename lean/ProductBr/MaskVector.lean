import ProductBr.PoissonGrid
import ProductBr.Pattern

noncomputable section
open Finset Real
namespace ProductBr.Poi

open scoped Classical

variable {κ : Type} [Fintype κ] {N : ℕ}

def amount (x : κ → Cap N) : ℝ := ∑ i, ((x i).val:ℝ)

def dist (x y : κ → Cap N) : ℝ := ∑ i, |((x i).val:ℝ) - (y i).val|

lemma amount_nn (x : κ → Cap N) : 0 ≤ amount x := sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma dist_le (x y : κ → Cap N) : dist x y ≤ amount x + amount y := by
  unfold dist amount
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => (abs_sub _ _).trans_eq
    (by rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)])

@[simp] lemma dist_self (x : κ → Cap N) : dist x x = 0 := by simp [dist]

lemma component (x y : κ → Cap N) (i : κ) :
    |((x i).val:ℝ) - (y i).val| ≤ dist x y :=
  single_le_sum (f:=fun j => |((x j).val:ℝ) - (y j).val|) (fun _ _ => abs_nonneg _) (mem_univ i)

variable [DecidableEq κ]

def encode (N : ℕ) (x : Finset κ) : κ → Cap N :=
  fun i => cap N (if i ∈ x then 1 else 0)

omit [Fintype κ] in
@[simp] lemma digit (x : Finset κ) (i : κ) :
    ((encode N x i).val:ℝ) = bit (i ∈ x) := by
  by_cases hi : i ∈ x <;> simp [encode,cap,hi]

omit [Fintype κ] in
lemma encode_inj (N : ℕ) : Function.Injective (encode N (κ:=κ)) := by
  intro x y h
  ext i
  have he := congrArg (fun z : κ → Cap N => ((z i).val:ℝ)) h
  simp only [digit] at he
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp_all

@[simp] lemma total_encoded (x : Finset κ) :
    amount (encode N x) = (x.card:ℝ) := by
  rw [amount]
  simp only [digit,sum_bit]
  simp

def encoded (N : ℕ) (P : Law (Finset κ)) := P.map (encode N)

lemma encoded_atom (N : ℕ) (P : Law (Finset κ)) (x : Finset κ) :
    (encoded N P).w (encode N x) = P.w x := by
  rw [← Law.pr_atom,encoded,Law.map_pr]
  simp_rw [(encode_inj N).eq_iff]
  exact P.pr_atom x

lemma support (N : ℕ) (P : Law (Finset κ)) (x : κ → Cap N) (hx : 0 < (encoded N P).w x) :
    amount x ≤ Fintype.card κ := by
  by_cases h : ∃ a, encode N a = x
  · obtain ⟨a,rfl⟩ := h
    rw [total_encoded]
    exact_mod_cast card_le_univ a
  push_neg at h
  rw [← Law.pr_atom,encoded,Law.map_pr] at hx
  simp [Law.pr,h] at hx

end ProductBr.Poi
