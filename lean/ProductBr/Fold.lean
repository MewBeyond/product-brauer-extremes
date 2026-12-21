import ProductBr.TraceLift
import Mathlib.Algebra.Polynomial.Reverse

noncomputable section
open Polynomial
namespace ProductBr.Form

variable {K : Type} [Field K] {μ : K} {g : ℕ} {p q : K[X]}

def Fold (μ : K) (g : ℕ) (p : K[X]) :=
  p.comp (C μ*X) = C (μ^g) * reflect (2*g) p

def shell (μ : K) (g : ℕ) := (X^2+C μ)^g

lemma shell_degree (μ : K) (g : ℕ) : (shell μ g).natDegree = 2*g := by
  rw [shell,natDegree_pow,natDegree_X_pow_add_C,Nat.mul_comm]

lemma shell_top (μ : K) (g : ℕ) : (shell μ g).coeff (2*g) = 1 := by
  rw [← shell_degree μ g]
  exact ((monic_X_pow_add_C μ (by decide : 2 ≠ 0)).pow g).coeff_natDegree

lemma Fold.mul {k : ℕ} (hp : Fold μ g p) (hq : Fold μ k q)
    (hp' : p.natDegree ≤ 2*g) (hq' : q.natDegree ≤ 2*k) :
    Fold μ (g+k) (p*q) := by
  rw [Fold,mul_comp,hp,hq,mul_add,reflect_mul _ _ hp' hq',pow_add,map_mul]
  ring

lemma shell_fold (μ : K) (g : ℕ) : Fold μ g (shell μ g) := by
  have h : Fold μ 1 (X^2+C μ) := by
    rw [Fold,pow_one,mul_one,reflect_add,reflect_monomial,revAt_le le_rfl,
      tsub_self,reflect_C,add_comp,pow_comp,X_comp,C_comp]
    ring
  induction g with
  | zero =>
    simp only [Fold,shell,pow_zero,mul_zero,one_comp,map_one,one_mul]
    simp
  | succ g ih =>
    unfold shell
    rw [pow_succ]
    exact ih.mul h (shell_degree _ _).le (by simp)

lemma Fold.strip (hp : Fold μ g p) (a : K) :
    Fold μ g (p - C a * shell μ g) := by
  rw [Fold,sub_comp,mul_comp,C_comp,reflect_sub,reflect_C_mul,hp,shell_fold μ g]
  ring

end ProductBr.Form
