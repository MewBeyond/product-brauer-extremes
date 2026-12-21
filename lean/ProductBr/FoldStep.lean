import ProductBr.Fold

noncomputable section
open Polynomial
namespace ProductBr.Form

variable {K : Type} [Field K] {μ : K} {g : ℕ} {p q : K[X]}

lemma Fold.ends (h : Fold μ g p) : p.coeff 0 = μ^g * p.coeff (2*g) := by
  have e := congrArg (fun f => coeff f 0) h
  simp only [comp_C_mul_X_coeff,pow_zero,mul_one,coeff_C_mul,coeff_reflect,
    revAt_le (Nat.zero_le _),tsub_zero] at e
  exact e

lemma center (hq : q.natDegree ≤ 2*g) :
    reflect (2*(g+1)) (q*X) = reflect (2*g) q * X := by
  have he : reflect (2*g+1) q = reflect (2*g) q * X := by
    have h := reflect_mul q (C 1) hq (F:=2*g) (G:=1) (by simp)
    rw [reflect_C] at h
    simpa only [map_one,pow_one,mul_one,one_mul] using h
  have hr : reflect 1 (X : K[X]) = 1 := by
    have := reflect_monomial (R:=K) 1 1
    simpa only [revAt_le le_rfl,tsub_self,pow_zero,pow_one] using this
  rw [show 2*(g+1)=2*g+1+1 by omega,
    reflect_mul q X (F:=2*g+1) (G:=1) (by omega) (by simp),he,hr,mul_one]

lemma inner (hu : μ ≠ 0) (hq : q.natDegree ≤ 2*g) (h : Fold μ (g+1) (q*X)) :
    Fold μ g q := by
  rw [Fold,mul_comp,X_comp,center hq,pow_succ,map_mul] at h
  apply mul_right_cancel₀ (mul_ne_zero (C_ne_zero.mpr hu) X_ne_zero)
  exact h.trans (by ring)

theorem Fold.lower (hu : μ ≠ 0) (hp : p.natDegree ≤ 2*(g+1)) (h : Fold μ (g+1) p) :
    ∃ q : K[X], q.natDegree ≤ 2*g ∧ Fold μ g q ∧
      p = C (p.coeff (2*(g+1))) * shell μ (g+1) + q * X := by
  let a := p.coeff (2*(g+1))
  let r := p - C a * shell μ (g+1)
  have hr := h.strip a
  have hz : r.coeff (2*(g+1)) = 0 := by
    rw [show r = p - C a * shell μ (g+1) from rfl,coeff_sub,coeff_C_mul,
      shell_top,mul_one]
    exact sub_self _
  have hr0 : r.coeff 0 = 0 := by rw [hr.ends,hz,mul_zero]
  have hd : r.natDegree ≤ 2*g+1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rcases eq_or_ne i (2*(g+1)) with rfl|he
    · exact hz
    rw [show r = p - C a * shell μ (g+1) from rfl,coeff_sub,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (p:=p) (by omega),
      coeff_eq_zero_of_natDegree_lt (p:=shell μ (g+1)) (by rw [shell_degree]; omega)]
    ring
  have hq : r.divX.natDegree ≤ 2*g := by
    rw [natDegree_divX_eq_natDegree_tsub_one]; omega
  have he : r.divX * X = r := by simpa [hr0] using divX_mul_X_add r
  refine ⟨_,hq,inner hu hq (by rw [he]; exact hr),?_⟩
  rw [he]
  exact (add_sub_cancel _ _).symm

end ProductBr.Form
