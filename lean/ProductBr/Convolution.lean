import ProductBr.Coarsen
import ProductBr.Coordinates
import Mathlib.Algebra.BigOperators.Field

noncomputable section
open Finset Real
namespace ProductBr.Poi

open scoped Classical

lemma add_rates (r s : ℝ) (j : ℕ) :
    mass (r+s) j = ∑ k ∈ range (j+1), mass r k * mass s (j-k) := by
  rw [mass,add_pow,Finset.sum_div,mul_sum,neg_add,exp_add]
  refine sum_congr rfl fun k hk => ?_
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hk)),mass,mass]
  have h : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma weight_below {r : ℝ} (N : ℕ) (hr : 0 ≤ r) (j : ℕ) (hj : j < N+2) :
    (censored N hr).pr (fun x => x.val = j) = mass r j := by
  let i : Cap N := ⟨j,by omega⟩
  rw [Law.pr_cong _ (B:=fun x => x = i) (fun _ => Fin.ext_iff.symm),
      Law.pr_atom,weight _ _ _ (by exact hj)]

lemma plus_event (x y j : ℕ) :
    bit (x+y=j) = ∑ k ∈ range (j+1), bit (x=k) * bit (y=j-k) := by
  by_cases h : x ≤ j
  · have he : x+y=j ↔ y=j-x := by omega
    rw [sum_eq_single_of_mem x (mem_range.mpr (by omega))]
    · simp [he]
    intro b _ hb; simp [Ne.symm hb]
  have hn : ¬x+y=j := by omega
  rw [bit_no hn]
  symm
  refine sum_eq_zero fun i hi => ?_
  have := mem_range.mp hi
  simp [show x ≠ i by omega]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ι → ℝ} (N : ℕ) (hr : ∀ i, 0 ≤ r i)

def row := Law.family fun i => censored N (hr i)

lemma convolution (s : Finset ι) (j : ℕ) (hj : j < N+2) :
    (row N hr).pr (fun x => ∑ i ∈ s, (x i).val = j) = mass (∑ i ∈ s, r i) j := by
  induction s using Finset.induction generalizing j with
  | empty =>
    cases j <;> simp [Law.pr,mass]
  | @insert i s hi ih =>
    let D := fun i => censored N (hr i)
    simp only [sum_insert hi, Law.pr,plus_event, add_rates]
    rw [Law.sum (row N hr) (range (j+1)) (fun k x =>
      bit ((x i).val=k)*bit ((∑ u ∈ s, (x u).val)=j-k))]
    refine sum_congr rfl fun k hk => ?_
    have h1 : Reads {i} (fun x : ι → Cap N => bit ((x i).val=k)) := by
      intro x y he; simp only [he _ (mem_singleton_self _)]
    have h2 : Reads s (fun x : ι → Cap N => bit ((∑ u ∈ s, (x u).val)=j-k)) := by
      intro x y he
      simp only [sum_congr (s₁:=s) (s₂:=s) (f:=fun u => (x u).val)
        (g:=fun u => (y u).val) rfl (fun u hu => by simp only [he u hu])]
    have hk' := mem_range.mp hk
    refine (Law.separate D h1 h2 (by simpa using hi)).trans ?_
    rw [Law.family_eval D i (fun z => bit (z.val=k))]
    exact congrArg₂ (· * ·) (weight_below N (hr i) k (by omega)) (ih (j-k) (by omega))

theorem row_cap :
    (row N hr).map (fun x => cap N (∑ i, (x i).val)) =
      censored N (sum_nonneg fun i (_ : i ∈ univ) => hr i) := by
  let D := (row N hr).map (fun x => cap N (∑ i, (x i).val))
  let P := censored N (sum_nonneg fun i (_ : i ∈ univ) => hr i)
  let t : Cap N := Fin.last (N+2)
  have h : ∀ j : Cap N, j ≠ t → D.w j = P.w j := by
    intro j hj
    have hv : j.val < N+2 := by
      have hv := j.isLt
      have hn : j.val ≠ N+2 := fun e => hj (Fin.ext e)
      omega
    rw [← D.pr_atom]
    unfold D P
    rw [weight _ _ _ hv, Law.map_pr,← convolution N hr univ _ hv]
    apply Law.pr_cong; intro x
    rw [Fin.ext_iff]
    change min (∑ i, (x i).val) (N+2) = j.val ↔ _
    omega
  apply Law.ext; intro j
  change D.w j = P.w j
  by_cases he : j = t
  · subst j
    have he := D.total.trans P.total.symm
    rw [← add_sum_erase _ _ (mem_univ t), ← add_sum_erase _ P.w (mem_univ t)] at he
    have hsub : ∑ i ∈ univ.erase t, D.w i = ∑ i ∈ univ.erase t, P.w i :=
      sum_congr rfl fun _ hi => h _ (mem_erase.mp hi).1
    rw [hsub] at he
    exact add_right_cancel he
  exact h j he

theorem row_event (A : ℕ → Prop) (hc : ∀ n, N+2 ≤ n → (A n ↔ A (N+2))) :
    (row N hr).pr (fun x => A (∑ i, (x i).val)) = pr (∑ i, r i) A := by
  have ht : ∀ n, A (cap N n).val ↔ A n := by
    intro n
    change A (min n (N+2)) ↔ _
    rcases le_total n (N+2) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h]; exact (hc n h).symm
  have hh := congrArg (fun M => M.pr (fun j => A j.val)) (row_cap N hr)
  simpa only [Law.map_pr,censored,push_pr,ht] using hh

end ProductBr.Poi
