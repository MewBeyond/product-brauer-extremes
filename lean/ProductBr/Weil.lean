import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Stirling

noncomputable section
open Finset
namespace ProductBr.Surface

variable {A I H : Type} [CommRing A] [Fintype I] [Fintype H]
  {σ : A →+* ℂ} {Q B : ℕ} {a : I → A} {b : H → A}

/-- The root formula for the resultant of two monic polynomials,
with the roots indexed with multiplicity. -/
def cross (a : I → A) (b : H → A) : A := ∏ i, ∏ j, (a i - b j)

lemma cross_map {R : Type} [CommRing R] (f : A →+* R) (a : I → A) (b : H → A) :
    f (cross a b) = cross (fun i => f (a i)) (fun j => f (b j)) := by
  simp [cross,map_prod]

lemma cross_zero {R : Type} [CommRing R] [IsDomain R] (u : I → R) (v : H → R) :
    cross u v = 0 ↔ ∃ i j, u i = v j := by
  simp [cross,prod_eq_zero_iff,sub_eq_zero]

def four (q x y : ℂ) := (1-x*y/q)*(1-x/y)*(1-y/x)*(1-q/(x*y))

lemma four_factors {q x y : ℂ} (hq : q ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    four q x y = ((x+q/x)-(y+q/y))^2/q := by
  unfold four
  field_simp
  ring

structure Weil (σ : A →+* ℂ) (Q : ℕ) (a : I → A) where
  root : I → ℂ
  nonzero (i : I) : root i ≠ 0
  trace (i : I) : σ (a i) = root i + Q / root i
  size (i : I) : ‖σ (a i)‖ ≤ 2 * Real.sqrt Q

/-- The noncoincident, two-fibre Artin–Tate expression before pairing
the four tensor factors. B denotes the full order. -/
def ArtinTate (U : Weil σ Q a) (V : Weil σ Q b) (B : ℕ) : Prop :=
  (∀ i j, σ (a i) ≠ σ (b j)) →
  (∏ i, ∏ j, four Q (U.root i) (V.root j)) =
    (B:ℂ) / (Q:ℂ) ^ (Fintype.card I * Fintype.card H)

theorem paired (U : Weil σ Q a) (V : Weil σ Q b) (hq : 0 < Q) :
    (∏ i, ∏ j, four Q (U.root i) (V.root j)) =
    σ (cross a b) ^ 2 / (Q:ℂ) ^ (Fintype.card I * Fintype.card H) := by
  have h : ∀ i j, four Q (U.root i) (V.root j) =
      (σ (a i) - σ (b j))^2 / (Q:ℂ) := by
    intro i j
    rw [U.trace,V.trace]
    exact four_factors (Nat.cast_ne_zero.mpr hq.ne') (U.nonzero i) (V.nonzero j)
  simp only [h,prod_div_distrib,prod_const,card_univ,prod_pow,cross,map_prod,map_sub,
    ← pow_mul, Nat.mul_comm (Fintype.card H)]

theorem order (U : Weil σ Q a) (V : Weil σ Q b) (hq : 0 < Q)
    (hi : Function.Injective σ) (atp : ArtinTate U V B) (h : cross a b ≠ 0) :
    (B:A) = cross a b ^ 2 := by
  have hh : ∀ i j, σ (a i) ≠ σ (b j) := by
    intro i j e
    exact h (prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (sub_eq_zero.mpr (hi e))))
  have he := (atp hh).symm.trans (paired U V hq)
  apply hi
  rw [map_natCast,map_pow]
  exact (div_left_inj' (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne'))).mp he

theorem bound (U : Weil σ Q a) (V : Weil σ Q b) :
    ‖σ (cross a b)‖ ≤ (4 * Real.sqrt Q) ^ (Fintype.card I * Fintype.card H) := by
  rw [cross_map,cross,norm_prod]
  simp_rw [norm_prod]
  calc
    _ ≤ ∏ _i : I, ∏ _j : H, (4 * Real.sqrt Q) := by
      refine prod_le_prod (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _) fun i _ =>
        prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
      exact (norm_sub_le _ _).trans (by linarith [U.size i,V.size j])
    _ = _ := by simp [← pow_mul,mul_comm]

theorem order_bound (U : Weil σ Q a) (V : Weil σ Q b) (hq : 2 ≤ Q)
    (hi : Function.Injective σ) (atp : ArtinTate U V B) (h : cross a b ≠ 0) :
    0 < B ∧ B ≤ Q ^ (5 * (Fintype.card I * Fintype.card H)) := by
  have he := order U V (by omega) hi atp h
  have hc := congrArg σ he
  rw [map_natCast,map_pow] at hc
  constructor
  · by_contra! hc0
    have hz : σ (cross a b) = 0 := by
      rw [show B = 0 by omega,Nat.cast_zero] at hc
      exact sq_eq_zero_iff.mp hc.symm
    exact h (hi (hz.trans (map_zero _).symm))
  have h1 : (B:ℝ) = ‖σ (cross a b)‖ ^ 2 := by
    rw [← norm_pow,← hc,Complex.norm_natCast]
  have ht : (4 * Real.sqrt Q)^2 ≤ (Q:ℝ)^5 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hp : (2:ℝ) ≤ Q := by exact_mod_cast hq
    rw [show (4:ℝ)^2 = 2^4 by norm_num,pow_succ (Q:ℝ) 4]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hp 4) (Nat.cast_nonneg Q)
  suffices (B:ℝ) ≤ (Q:ℝ) ^ (5 * (Fintype.card I * Fintype.card H)) by exact_mod_cast this
  rw [h1,pow_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (bound U V) 2).trans ?_
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) ht _

end ProductBr.Surface
