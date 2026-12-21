import ProductBr.SimpleFrame

noncomputable section
open Finset
namespace ProductBr.Form

open scoped Classical
variable {K V L : Type} [Field K] [AddCommGroup V] [Module K V] [Field L] [Algebra K L]
  {μ : K} {J : Form K V} {a : L}

def Generated (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] (a : L) :=
  Algebra.adjoin K ({a} : Set L) = ⊤

namespace Frame
lemma transport (ha : a ≠ 0) (gen : Generated K a) (z : L) :
    ∃ b : L, ∀ (f : Frame J μ a) (x y : L), f.D x (z*y) = f.D (b*x) y := by
  have h : z ∈ Algebra.adjoin K ({a} : Set L) := gen.symm ▸ (show z ∈ (⊤ : Subalgebra K L) by trivial)
  induction h using Algebra.adjoin_induction with
  | mem z hz =>
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨_,fun f x y => f.transferR ha x y⟩
  | algebraMap c => exact ⟨_,fun f x y => (f.scalar c x y).symm⟩
  | add u v _ _ hu hv =>
    obtain ⟨b,hb⟩ := hu
    obtain ⟨c,hc⟩ := hv
    refine ⟨b+c,fun f x y => ?_⟩
    unfold D
    rw [add_mul,add_mul,map_add,map_add,J.addR,J.add]
    exact congrArg₂ (· + ·) (hb f x y) (hc f x y)
  | mul u v _ _ hu hv =>
    obtain ⟨b,hb⟩ := hu
    obtain ⟨c,hc⟩ := hv
    exact ⟨c*b,fun f x y => by rw [mul_assoc,hb,hc,mul_assoc]⟩

lemma gram [NeZero (2:K)] (ha : a ≠ 0) (gen : Generated K a)
    (f g : Frame J μ a) (he : f.code ha = g.code ha) (x y : L) :
    J.B (f.w x) (f.w y) = J.B (g.w x) (g.w y) := by
  obtain ⟨b,hb⟩ := transport (J := J) (μ := μ) ha gen y
  have h : f.D (b*x) 1 = g.D (b*x) 1 :=
    DFunLike.congr_fun he (Submodule.Quotient.mk (b*x))
  have he' := (hb f x 1).trans (h.trans (hb g x 1).symm)
  rw [mul_one] at he'
  exact he'

end Frame

def linEnum (K L : Type) [Field K] [AddCommGroup L] [Module K L]
    [Fintype K] [Fintype L] : Fintype (L →ₗ[K] K) :=
  Fintype.ofInjective (fun f x => f x) (fun _ _ h => LinearMap.ext (congrFun h))

lemma code_size [Fintype K] [Fintype L] (U : Submodule K L)
    [Fintype ((L ⧸ U) →ₗ[K] K)] :
    Fintype.card ((L ⧸ U) →ₗ[K] K) * Fintype.card K ^ Module.finrank K U =
      Fintype.card L := by
  rw [Module.card_eq_pow_finrank (K := K) (V := ((L ⧸ U) →ₗ[K] K)),
    Module.finrank_linearMap K K,Module.finrank_self,mul_one,← pow_add,
    Submodule.finrank_quotient_add_finrank,Module.card_eq_pow_finrank (K := K) (V := L)]

lemma degree_pos [Fintype L] : 0 < traceDegree μ a := by
  have h : (1:L) ∈ traceSpace μ a := Subalgebra.one_mem _
  haveI : Nontrivial (traceSpace μ a) :=
    ⟨⟨⟨1,h⟩,0,fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
  exact Module.finrank_pos

end ProductBr.Form
