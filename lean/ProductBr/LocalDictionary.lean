import ProductBr.Bridge
import ProductBr.RealPolynomial
import ProductBr.Profile

noncomputable section
open Polynomial Module
namespace ProductBr.Form

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] [Fintype W] [Fintype K]
    {J : Form K V} {H : Form K W} {μ : K} {g r : ℕ}
    (F : J.Sim μ) (G : H.Sim μ) (hu : μ ≠ 0) (hd : finrank K V = 2*g)
    (hr : finrank K W = 2*r)

theorem root_iff (t : K) : linearHit F t ↔ (tracePoly F hu hd).IsRoot t := by
  rw [linear_test,(trace_spec F hu hd).2.2,← lift_linear,
    cofactor hu (trace_spec F hu hd).1 (monic_X_sub_C t),isCoprime_comm,
    (irreducible_X_sub_C t).coprime_iff_not_dvd,not_not,dvd_iff_isRoot]

theorem totals : Profile.hits μ none (profile F) (profile G) ↔
    ¬IsCoprime (tracePoly F hu hd) (tracePoly G hu hr) := by
  rw [hits_total _ _ hu,(trace_spec F hu hd).2.2,(trace_spec G hu hr).2.2]
  exact cofactor hu (trace_spec F hu hd).1 (trace_spec G hu hr).1

theorem colored (c : Bool) : Profile.hits μ (some c) (profile F) (profile G) ↔
    ∃ t, (tracePoly F hu hd).IsRoot t ∧ (tracePoly G hu hr).IsRoot t ∧ Quadratic.mark c μ t := by
  simp [Profile.hits,Profile.primary,Profile.accepts,profile,root_iff F hu hd,root_iff G hu hr]

end ProductBr.Form
