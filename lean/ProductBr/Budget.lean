import ProductBr.Window
import ProductBr.Kubilius

noncomputable section
open Finset Real
namespace ProductBr.Window

def residual (Q : ℕ) (C : ℝ) := C * exp (-(log Q)/4)
def saving (u : ℕ) := exp (-((u:ℝ)*log u)/4)
def price (Q : ℕ) (C : ℝ) (u : ℕ) :=
  (1 + 2*exp 2) * saving u + residual Q C
def zeroPrice (Q d : ℕ) (C : ℝ) :=
  4*d*exp (-top Q C) + residual Q C
def loss (d F : ℕ) (C : ℝ) (u : ℕ) :=
  (omitTo F C:ℝ) + 5*(d:ℝ)^2*(scale C*u)

variable {Q F u : ℕ} {C : ℝ} (h : Valid Q F C u)
include h

lemma Valid.error {a : ℝ} (ha : a ≤ (37+13*C)*top Q C) :
    C * exp (-(log Q)/2) * exp a ≤ residual Q C := by
  have hc : 0 ≤ C := le_trans zero_le_one h.hc
  have hm : (37+13*C)*top Q C ≤ scale C/4*top Q C := by
    apply mul_le_mul_of_nonneg_right _ (le_trans zero_le_one h.ht)
    unfold scale; linarith
  have he : scale C/4*top Q C = log Q/4 := by unfold top; field_simp [h.sc.ne']
  rw [residual,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hc

lemma Valid.chop : C * √(u:ℝ) ≤ (u:ℝ)/4 := by
  have hc : 1 ≤ C := h.hc
  have he : 1 ≤ exp (2 * (4*C)) := one_le_exp (by linarith)
  have hs := (le_mul_of_one_le_left (sq_nonneg _) he).trans h.cut
  have hh : 4*C ≤ √(u:ℝ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hh (sqrt_nonneg (u:ℝ)),sq_sqrt (Nat.cast_nonneg (α:=ℝ) u)]

lemma Valid.charge : Block.sieveError u (length Q C u) C (C*exp (-(log Q)/2)) ≤ price Q C u := by
  have ht : 0 ≤ log (u:ℝ) := log_nonneg (by linarith [h.hu])
  have hu : 0 ≤ (u:ℝ)*log u := by positivity
  have h1 : exp (-(u*log u)/2 + C * √(u:ℝ) * log u) ≤ saving u := by
    unfold saving
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h.chop ht])
  have h2 : exp (-(u*log u)/2) ≤ saving u :=
    exp_le_exp.mpr (by linarith)
  rw [Block.sieveError,h.product,Block.decay,price,add_mul 1 (2*exp 2) _,one_mul]
  exact add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) (h.error le_rfl)

theorem Valid.sieve {A : Type} [Fintype A] (o : A) (D : Index Q F C u → Law A)
    (P : Law (Index Q F C u → A))
    (hl : Levels P (Law.family D) (fun i => C * (primes Q F C u).cost i) (C*exp (-(log Q)/2)))
    (hr : ∀ i, Block.rate o D i ≤ C / (primes Q F C u).norm i) :
    Variation P (Law.family D) (price Q C u) := by
  have hh : ∀ i, Block.rate o D i ≤ 1/2 := by
    intro i
    refine (hr i).trans ?_
    rw [div_le_div_iff₀ ((primes Q F C u).pos i) (by norm_num)]
    linarith [(lower i).2.2]
  have hc := le_trans zero_le_one h.hc
  exact fun E => (Block.kubilius (primes Q F C u) o D h.pos hc (by positivity)
    h.hu h.cut (fun i => (lower i).2.1) upper hr hh P hl E).trans h.charge

end ProductBr.Window
