import ProductBr.SimpleWitness
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

noncomputable section
open Finset Polynomial
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V] {J : Form K V} {μ : K}

lemma factor_minpoly (F : Module.End K V) (p : K[X]) [Fact (Irreducible p)]
    (h : p ∣ F.charpoly) : p ∣ minpoly K F := by
  let L := AdjoinRoot p
  let G := F.baseChange L
  let a := AdjoinRoot.root p
  have he : Module.End.HasEigenvalue G a := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,IsRoot.def,
      LinearMap.charpoly_baseChange,eval_map_algebraMap]
    exact (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_eq_zero.mpr h)
  have hv := Module.End.isRoot_of_hasEigenvalue he
  have hm : (aeval G) ((minpoly K F).map (algebraMap K L)) = 0 := by
    rw [aeval_map_algebraMap]
    change aeval ((Module.End.baseChangeHom K L V) F) (minpoly K F) = 0
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  obtain ⟨q,hq⟩ := minpoly.dvd L G hm
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq,← eval_map_algebraMap,hq,eval_mul]
  exact mul_eq_zero_of_left (IsRoot.def.mp hv) _

lemma factor_vector (F : Module.End K V) (p : K[X]) (hp : Irreducible p)
    (h : p ∣ minpoly K F) : ∃ v : V, v ≠ 0 ∧ aeval F p v = 0 := by
  obtain ⟨q,hq⟩ := h
  have hn : q ≠ 0 := by
    intro h0
    exact minpoly.ne_zero (LinearMap.isIntegral F) (hq.trans (by rw [h0,mul_zero]))
  have hzero := minpoly.aeval K F
  rw [hq,map_mul] at hzero
  have ht : aeval F q ≠ 0 := by
    intro e
    have hd := natDegree_le_of_dvd (minpoly.dvd K F e) hn
    rw [hq,natDegree_mul hp.ne_zero hn] at hd
    have hh := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
    omega
  have hv : ∃ x, aeval F q x ≠ 0 := by
    by_contra! hall
    exact ht (LinearMap.ext hall)
  obtain ⟨x,hx⟩ := hv
  exact ⟨_,hx,DFunLike.congr_fun hzero x⟩

theorem char_root (F : Sim J μ) (p : K[X]) [hp : Fact (Irreducible p)]
    (h : p ∣ F.e.toLinearMap.charpoly) :
    Root F (AdjoinRoot.root p) := by
  obtain ⟨_,hv,he⟩ := factor_vector _ p hp.out (factor_minpoly _ p h)
  exact simple_witness F p hv he

omit [Fintype V] in
lemma frame_eval (F : Sim J μ) {p : K[X]} [Fact (Irreducible p)]
    {w : AdjoinRoot p →ₗ[K] V}
    (he : ∀ x, F.e (w x) = w (AdjoinRoot.root p*x)) (q : K[X]) :
    ∀ x, (aeval F.e.toLinearMap q) (w x) = w (AdjoinRoot.mk p q * x) := by
  induction q using Polynomial.induction_on' with
  | add r s hr hs =>
    intro x
    rw [map_add,LinearMap.add_apply,hr,hs,map_add,add_mul,map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      intro x
      rw [pow_zero,mul_one,aeval_C,AdjoinRoot.mk_C]
      change c • w x = w (algebraMap K (AdjoinRoot p) c * x)
      rw [← Algebra.smul_def,map_smul]
    | succ n ih =>
      intro x
      rw [pow_succ',← mul_assoc,mul_comm (C c) X,mul_assoc,map_mul,aeval_X,
        Module.End.mul_apply,ih,map_mul (AdjoinRoot.mk p) X,AdjoinRoot.mk_X,mul_assoc]
      exact he _

theorem char_root_iff (F : Sim J μ) (p : K[X]) [Fact (Irreducible p)] :
    p ∣ F.e.toLinearMap.charpoly ↔ Root F (AdjoinRoot.root p) := by
  refine ⟨char_root F p,?_⟩
  rintro ⟨w,hw,he⟩
  have e := frame_eval F he F.e.toLinearMap.charpoly 1
  rw [LinearMap.aeval_self_charpoly,mul_one,LinearMap.zero_apply] at e
  exact AdjoinRoot.mk_eq_zero.mp (hw (e.symm.trans (map_zero _).symm))

end ProductBr.Form
