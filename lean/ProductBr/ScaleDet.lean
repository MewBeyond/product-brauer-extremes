import ProductBr.HalfRank

noncomputable section
open Module
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V] [Fintype K]
  {J : Form K V} {μ : K}

theorem fullFix.det {f : J.Sim μ} (h : fullFix f) (hn : μ ≠ 0) :
    LinearMap.det f.e.toLinearMap = μ ^ (finrank K V / 2) := by
  by_cases hu : μ = 1
  · subst μ
    rw [one_pow]
    apply unipotent
    intro x
    have hx := h.difference x
    rw [one_smul] at hx
    exact hx
  classical
  let S := fixed f
  obtain ⟨W,hw⟩ := S.exists_isCompl
  let e := S.prodEquivOfIsCompl W hw
  let A := (LinearMap.id (R:=K) (M:=S)).prodMap (μ⁻¹ • (LinearMap.id (R:=K) (M:=W)))
  let a := e.toLinearMap.comp (A.comp e.symm.toLinearMap)
  have ha (u : S) (w : W) : a (e (u,w)) = u.val + μ⁻¹ • w.val := by
    change e (A (e.symm (e (u,w)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hz (u : S) : a u.val = u.val := by
    simpa only [show e (u,0) = u.val from add_zero _,Submodule.coe_zero,smul_zero,add_zero]
      using ha u 0
  have hf (x : V) : f.e (a x) - x ∈ S := by
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective x
    rw [ha,map_add,(mem_fixed _).mp u.property]
    change _ - (u.val + w.val) ∈ S
    rw [add_sub_add_left_eq_sub]
    simpa only [smul_smul,mul_inv_cancel₀ hn,one_smul] using h.difference (μ⁻¹ • w.val)
  have hd : LinearMap.det (f.e.toLinearMap.comp a) = 1 := by
    apply unipotent
    intro x
    let y : S := ⟨f.e (a x)-x,hf x⟩
    change f.e (a y.val) = y.val
    rw [hz]
    exact y.property
  letI : Module.Finite K V := Module.Finite.of_finite
  rw [LinearMap.det_comp] at hd
  have he : LinearMap.det a = LinearMap.det A := LinearMap.det_conj A e
  rw [he,show LinearMap.det A = _ from LinearMap.det_prodMap _ _,
      LinearMap.det_smul,LinearMap.det_id,LinearMap.det_id,one_mul,mul_one,h.other hu hw,
      inv_pow] at hd
  exact (mul_inv_eq_one₀ (pow_ne_zero _ hn)).mp hd

/-- The similitude multiplier determines the determinant, with no sign ambiguity. -/
theorem multiplier_det (g : J.Sim μ) (h : μ ≠ 0) :
    LinearMap.det g.e.toLinearMap = μ ^ (finrank K V / 2) := by
  obtain ⟨f,hf,hd⟩ := enlarge g
  exact hf.symm.trans (hd.det h)

end ProductBr.Form
