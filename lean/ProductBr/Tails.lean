import ProductBr.CostGrid
import ProductBr.CoupledWord

noncomputable section
open Finset Real
namespace ProductBr

def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sign_square (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
@[simp] lemma abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
@[simp] lemma sign_inv (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

lemma sign_change (b : Bool) (x y : ℝ) :
    |sign b*x-sign b*y| = |x-y| := by rw [← mul_sub,abs_mul,abs_sign,one_mul]

def tail (r : ℝ) (b : Bool) (t : ℝ) := Poi.pr r (fun n => t < sign b * n)

def exceed {κ : Type} (b : κ → Bool) (t x : κ → ℝ) : Prop := ∀ i, t i < sign (b i)*x i

variable {κ Ω Λ : Type} [Fintype Ω] [Fintype Λ]
  {P : Law Ω} {D : Law Λ} {f : Ω → κ → ℝ} {g : Λ → κ → ℝ} {a r : ℝ}

theorem Link.upper (H : Link P D f g a r) (b : κ → Bool) (t : κ → ℝ) :
    P.pr (fun x => exceed b t (f x)) ≤
      D.pr (fun y => exceed b (fun i => t i-a) (g y)) + r := by
  apply H.bound
  intro x y he ha i
  have h := he i
  rw [← sign_change (b i)] at h
  linarith [(abs_le.mp h).2,ha i]

theorem Link.lower (H : Link P D f g a r) (b : κ → Bool) (t : κ → ℝ) :
    D.pr (fun y => exceed b (fun i => t i+a) (g y)) - r ≤
      P.pr (fun x => exceed b t (f x)) := by
  rw [sub_le_iff_le_add]
  apply H.reverse.bound
  intro y x he ha i
  have h := he i
  rw [← sign_change (b i)] at h
  linarith [(abs_le.mp h).2,ha i]

variable [Fintype κ] [DecidableEq κ]
  {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

lemma Poi.grid_tail (hr : ∀ i, 0 ≤ p i) (N : ℕ) (b : κ → Bool) (t : κ → ℝ)
    (ht : ∀ i, |t i| ≤ N) :
    (grid N hr κ).pr (fun y => exceed b t (columns N y)) =
      ∏ j, tail (∑ i, p i) (b j) (t j) := by
  have h : ∀ (j : κ) n, N+2 ≤ n →
      (t j < sign (b j) * (n:ℝ) ↔ t j < sign (b j) * ((N+2:ℕ):ℝ)) := by
    intro j n hn
    obtain ⟨h1,h2⟩ := abs_le.mp (ht j)
    have h3 : (N:ℝ)+2 ≤ n := by exact_mod_cast hn
    cases b j <;> simp only [sign,Bool.false_eq_true,if_false,if_true,Nat.cast_add,Nat.cast_ofNat]
    all_goals constructor <;> intro <;> linarith
  have e := grid_event N hr (fun j n => t j < sign (b j) * n) h
  simpa only [Nat.cast_sum,columns,tail,exceed] using e

end ProductBr
