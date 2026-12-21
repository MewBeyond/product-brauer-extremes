import ProductBr.OrbitBound
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section
open Finset
namespace ProductBr.Form

open scoped Classical

variable {K V L : Type} [Field K] [AddCommGroup V] [Module K V] [Field L] [Algebra K L]
  {μ : K} {J : Form K V} {a : L}

def rootTrace (μ : K) (a : L) := a + algebraMap K L μ / a

def traceSpace (μ : K) (a : L) : Submodule K L :=
  (Algebra.adjoin K {rootTrace μ a}).toSubmodule

def traceDegree (μ : K) (a : L) := Module.finrank K (traceSpace μ a)

structure Frame (J : Form K V) (μ : K) (a : L) where
  w : L →ₗ[K] V
  emb : Function.Injective w
  compat : ∀ x y, J.B (w (a*x)) (w (a*y)) = μ * J.B (w x) (w y)

namespace Frame

lemma ext {f g : Frame J μ a} (h : f.w = g.w) : f = g := by
  cases f; cases g; congr

instance finite [Fintype L] [Fintype V] : Fintype (Frame J μ a) :=
  Fintype.ofInjective (fun f x => f.w x) (fun _ _ e => ext (LinearMap.ext (congrFun e)))

variable (f : Frame J μ a)

def D (x y : L) := J.B (f.w x) (f.w y)

lemma skew (x y : L) : f.D x y = -f.D y x := J.skew _ _

lemma transfer (ha : a ≠ 0) (x y : L) :
    f.D (a*x) y = f.D x (algebraMap K L μ / a * y) := by
  have h := f.compat x (y/a)
  rw [mul_div_cancel₀ y ha] at h
  rw [show algebraMap K L μ / a * y = μ • (y/a) by rw [Algebra.smul_def]; ring]
  unfold D
  rw [h,map_smul,J.smulR]

lemma transferR (ha : a ≠ 0) (x y : L) :
    f.D x (a*y) = f.D (algebraMap K L μ / a * x) y := by
  rw [f.skew,f.transfer ha,f.skew (algebraMap K L μ / a * x) y]

lemma scalar (c : K) (x y : L) :
    f.D (algebraMap K L c*x) y = f.D x (algebraMap K L c*y) := by
  unfold D
  rw [← Algebra.smul_def,← Algebra.smul_def,map_smul,map_smul,J.smul,J.smulR]

lemma self_adj (ha : a ≠ 0) (x y : L) :
    f.D (rootTrace μ a * x) y = f.D x (rootTrace μ a * y) := by
  unfold rootTrace D
  rw [add_mul,add_mul,map_add,map_add,J.add,J.addR]
  exact (congrArg₂ (· + ·) (f.transfer ha x y) (f.transferR ha x y).symm).trans (add_comm _ _)

lemma trace_adj (ha : a ≠ 0) {z : L} (hz : z ∈ traceSpace μ a) (x y : L) :
    f.D (z*x) y = f.D x (z*y) := by
  change z ∈ Algebra.adjoin K {rootTrace μ a} at hz
  induction hz using Algebra.adjoin_induction generalizing x y with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact f.self_adj ha x y
  | algebraMap c => exact f.scalar c x y
  | add b c _ _ hb hc =>
    unfold D
    rw [add_mul,add_mul,map_add,map_add,J.add,J.addR]
    exact congrArg₂ (· + ·) (hb x y) (hc x y)
  | mul b c _ _ hb hc =>
    rw [mul_assoc,hb,hc,← mul_assoc,mul_comm c b]

def functional : L →ₗ[K] K where
  toFun z := f.D z 1
  map_add' x y := by simp only [D,map_add,J.add]
  map_smul' c x := by simp only [D,map_smul,J.smul,smul_eq_mul,RingHom.id_apply]

lemma kills [NeZero (2:K)] (ha : a ≠ 0) :
    traceSpace μ a ≤ LinearMap.ker f.functional := by
  intro z hz
  rw [LinearMap.mem_ker]
  change f.D z 1 = 0
  have e := f.trace_adj ha hz 1 1
  rw [mul_one] at e
  have h := f.skew z 1
  rw [← e] at h
  exact (mul_eq_zero.mp (show 2 * f.D z 1 = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left (NeZero.ne _)

def code [NeZero (2:K)] (ha : a ≠ 0) : (L ⧸ traceSpace μ a) →ₗ[K] K :=
  (traceSpace μ a).liftQ f.functional (f.kills ha)

end Frame

end ProductBr.Form
