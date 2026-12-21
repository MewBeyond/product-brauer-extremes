import ProductBr.FoldBack

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

variable {K L : Type} [Field K] [Field L] {μ : K} {g : ℕ} {f h : K[X]}

lemma raised_lead (μ : K) (hf : f.natDegree ≤ g) :
    (raised μ g f).coeff (g + f.natDegree) = f.leadingCoeff := by
  rw [raised,finset_sum_coeff,sum_eq_single_of_mem f.natDegree
    (mem_range.mpr (Nat.lt_succ_of_le hf))]
  · rw [coeff_mul_X_pow',if_pos (by omega),show g+f.natDegree-(g-f.natDegree)=
        2*f.natDegree by omega,coeff_C_mul,shell_top,mul_one,coeff_natDegree]
  intro i hi hn
  have h' := mem_range.mp hi
  rcases hn.lt_or_gt with he|he
  · rw [coeff_mul_X_pow',if_pos (by omega),coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (p:=shell μ i) (by rw [shell_degree]; omega),mul_zero]
  rw [coeff_eq_zero_of_natDegree_lt he,map_zero,zero_mul,zero_mul,coeff_zero]

lemma raised_sub (μ : K) (g : ℕ) (f h : K[X]) :
    raised μ g (f-h) = raised μ g f - raised μ g h := by
  simp only [raised,coeff_sub,map_sub,sub_mul,sum_sub_distrib]

lemma unique (hf : f.natDegree ≤ g) (hh : h.natDegree ≤ g)
    (he : raised μ g f = raised μ g h) : f = h := by
  have hd := (natDegree_sub_le f h).trans (max_le hf hh)
  have h1 := raised_lead μ hd
  rw [raised_sub,he,sub_self,coeff_zero] at h1
  exact sub_eq_zero.mp (leadingCoeff_eq_zero.mp h1.symm)

lemma raised_map (φ : K →+* L) (μ : K) (g : ℕ) (f : K[X]) :
    (raised μ g f).map φ = raised (φ μ) g (f.map φ) := by
  simp only [raised,Polynomial.map_sum,shell,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_add,map_X,map_C,coeff_map]

theorem unique_lift (hf : f.natDegree = h.natDegree)
    (he : lift μ f = lift μ h) : f = h := by
  apply unique (μ:=μ) hf.le le_rfl
  rw [← show raised μ h.natDegree f = lift μ f by rw [← hf]; rfl] at he
  exact he

end ProductBr.Form
