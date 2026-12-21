import ProductBr.CommonFactor

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ : K}

theorem linear_test [Fintype V] (F : Sim J μ) (t : K) :
    linearHit F t ↔ ¬ IsCoprime F.e.toLinearMap.charpoly (quadratic μ t) := by
  constructor
  · rintro ⟨x,hx,he⟩ ⟨p,q,eq⟩
    have e := DFunLike.congr_fun (congrArg (aeval F.e.toLinearMap) eq) x
    rw [linear_recurrence] at he
    have hz : aeval F.e.toLinearMap (quadratic μ t) x = 0 := by
      rw [evaluate_quadratic,he]; abel
    rw [map_add,map_mul,LinearMap.aeval_self_charpoly,mul_zero,zero_add,
        map_mul,Module.End.mul_apply,hz,map_zero,map_one,Module.End.one_apply] at e
    exact hx e.symm
  intro h
  obtain ⟨p,_,hp,hd,hq⟩ := (factor_test _ _).mp h
  letI : Fact (Irreducible p) := ⟨hp⟩
  obtain ⟨v,hv,he⟩ := factor_vector _ p hp (factor_minpoly _ p hd)
  obtain ⟨f,hf⟩ := hq
  have hz : aeval F.e.toLinearMap (quadratic μ t) v = 0 := by
    rw [hf,mul_comm,map_mul,Module.End.mul_apply,he,map_zero]
  rw [evaluate_quadratic] at hz
  refine ⟨v,hv,(linear_recurrence _ _ _).mpr ?_⟩
  apply sub_eq_zero.mp
  exact (show _ = F.e (F.e v) - t • F.e v + μ • v by abel).trans hz

lemma quadratic_map {L : Type} [Field L] (π : K →+* L) (μ t : K) :
    (quadratic μ t).map π = quadratic (π μ) (π t) := by simp [quadratic]

theorem distinct_trace (hμ : μ ≠ 0) (s t : K) :
    IsCoprime (quadratic μ s) (quadratic μ t) ↔ s ≠ t := by
  constructor
  · rintro hc rfl
    exact (quadratic μ s).not_isUnit_of_natDegree_pos
      (by rw [quadratic,natDegree_quadratic one_ne_zero]; decide)
      (hc.isUnit_of_dvd (dvd_refl _))
  intro h
  let a := C μ
  let b := C (s-t)
  let z : K[X] := C (μ⁻¹)
  let y : K[X] := C ((s-t)⁻¹)
  have h1 : a*z=1 := by simp [a,z,← map_mul,hμ]
  have h2 : b*y=1 := by unfold b y; rw [← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr h),map_one]
  have eq : quadratic μ t - quadratic μ s = b*X := by
    simp only [quadratic,b,map_sub,map_neg]
    ring
  have e : quadratic μ s = (X-C s)*X + a := by
    simp only [quadratic,a,map_one,map_neg]; ring
  refine ⟨z+z*(X-C s)*y,-z*(X-C s)*y,?_⟩
  calc
    _ = z*(quadratic μ s - (X-C s)*y*(quadratic μ t - quadratic μ s)) := by ring
    _ = 1 := by rw [eq,e,← mul_assoc, mul_assoc (X-C s) y b,mul_comm y b,h2,mul_one,
                      add_sub_cancel_left,mul_comm,h1]

variable {I H L : Type} [Fintype I] [Fintype H] [Field L]
  {π : K →+* L} {a : I → L} {b : H → L}

def Realizes [Fintype V] (F : Sim J μ) (π : K →+* L) (a : I → L) : Prop :=
  F.e.toLinearMap.charpoly.map π = ∏ i, quadratic (π μ) (a i)

variable [Fintype V] {F : Sim J μ}

theorem Realizes.linear (hμ : μ ≠ 0) (h : Realizes F π a) (t : K) :
    linearHit F t ↔ ∃ i, a i = π t := by
  rw [linear_test, ← Polynomial.isCoprime_map π, h, quadratic_map, IsCoprime.prod_left_iff]
  simp [distinct_trace (show π μ ≠ 0 by simpa using hμ)]

theorem Realizes.common {W : Type} [AddCommGroup W] [Module K W] [Fintype W]
    {J' : Form K W} {G : Sim J' μ} (hμ : μ ≠ 0) (h : Realizes F π a) (h' : Realizes G π b) :
    ¬ IsCoprime F.e.toLinearMap.charpoly G.e.toLinearMap.charpoly ↔ ∃ i j, a i = b j := by
  rw [← Polynomial.isCoprime_map π,h,h',IsCoprime.prod_left_iff]
  simp [IsCoprime.prod_right_iff,distinct_trace (show π μ ≠ 0 by simpa using hμ)]

end ProductBr.Form
