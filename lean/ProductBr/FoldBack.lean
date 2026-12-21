import ProductBr.FoldStep

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

variable {K : Type} [Field K] {μ : K} {g : ℕ} {p f : K[X]}

def raised (μ : K) (g : ℕ) (f : K[X]) :=
  ∑ i ∈ range (g+1), C (f.coeff i) * shell μ i * X^(g-i)

lemma raised_cons (μ c : K) (hf : f.natDegree ≤ g) :
    raised μ (g+1) (C c * X^(g+1)+f) =
      C c * shell μ (g+1) + (raised μ g f) * X := by
  rw [raised,sum_range_succ,coeff_add,coeff_C_mul_X_pow,if_pos rfl,
    coeff_eq_zero_of_natDegree_lt (p:=f) (by omega),add_zero,tsub_self,pow_zero,mul_one,
    add_comm,raised,sum_mul]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  have he := mem_range.mp hi
  rw [coeff_add,coeff_C_mul_X_pow,if_neg he.ne,zero_add,
    show g+1-i = g-i+1 by omega,pow_succ,← mul_assoc]

theorem Fold.present (hu : μ ≠ 0) (hp : p.natDegree ≤ 2*g) (h : Fold μ g p) :
    ∃ f : K[X], f.natDegree ≤ g ∧ f.coeff g = p.coeff (2*g) ∧ p = raised μ g f := by
  induction g generalizing p with
  | zero =>
    rw [Nat.mul_zero] at hp
    refine ⟨p,hp,rfl,?_⟩
    simpa [raised,shell] using eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | succ g ih =>
    obtain ⟨q,hq,hq',he⟩ := h.lower hu hp
    obtain ⟨f,hf,_,he'⟩ := ih hq hq'
    refine ⟨C (p.coeff (2*(g+1))) * X^(g+1) + f,(natDegree_add_le _ _).trans
      (max_le (natDegree_C_mul_X_pow_le _ _) (hf.trans (Nat.le_succ _))),?_,?_⟩
    · rw [coeff_add,coeff_C_mul_X_pow,if_pos rfl,
        coeff_eq_zero_of_natDegree_lt (p:=f) (by omega),add_zero]
    rw [raised_cons _ _ hf,← he',← he]

theorem realization (hu : μ ≠ 0) (hp : p.natDegree = 2*g) (hm : p.Monic)
    (h : Fold μ g p) :
    ∃ f : K[X], f.Monic ∧ f.natDegree = g ∧ p = lift μ f := by
  obtain ⟨f,hf,hc,he⟩ := h.present hu hp.le
  rw [← hp,hm.coeff_natDegree] at hc
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hf (hc ▸ one_ne_zero)
  refine ⟨f,monic_of_natDegree_le_of_coeff_eq_one _ hf hc,hd,?_⟩
  rw [lift,hd]
  exact he

end ProductBr.Form
