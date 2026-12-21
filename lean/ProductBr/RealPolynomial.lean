import ProductBr.Reciprocity
import ProductBr.FoldUnique
import ProductBr.TraceFactor

noncomputable section
open Polynomial Module
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype V] [Fintype K] {J : Form K V} {μ : K} {g : ℕ}
  (F : J.Sim μ) (hu : μ ≠ 0) (hd : finrank K V = 2*g)

include hu hd

theorem trace_exists :
    ∃ f : K[X], f.Monic ∧ f.natDegree = g ∧ F.e.toLinearMap.charpoly = lift μ f := by
  letI : Module.Finite K V := Module.Finite.of_finite
  exact realization hu (F.e.toLinearMap.charpoly_natDegree.trans hd)
    F.e.toLinearMap.charpoly_monic (reciprocal F hu hd)

def tracePoly : K[X] := (trace_exists F hu hd).choose

theorem trace_spec :
    (tracePoly F hu hd).Monic ∧ (tracePoly F hu hd).natDegree = g ∧
      F.e.toLinearMap.charpoly = lift μ (tracePoly F hu hd) :=
  (trace_exists F hu hd).choose_spec

theorem trace_unique (f : K[X]) (hf : f.natDegree = g)
    (e : F.e.toLinearMap.charpoly = lift μ f) : f = tracePoly F hu hd :=
  unique_lift (hf.trans (trace_spec F hu hd).2.1.symm)
    (e.symm.trans (trace_spec F hu hd).2.2)

variable [NeZero (2:K)] [Nonempty (J.Sim μ)]

theorem target (h : K[X]) (hm : h.Monic) (hh : Irreducible h) :
    (Law.uniform (J.Sim μ)).pr (fun F => h ∣ tracePoly F hu hd) ≤
      1 / ((Fintype.card K:ℝ)^h.natDegree - 1) :=
  (Law.pr_mono _ (fun F hh' => (show factorHit F h from
    ⟨_,(trace_spec F hu hd).2.2, hh'⟩))).trans (real_factor hu h hm hh)

end ProductBr.Form
