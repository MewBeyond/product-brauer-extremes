import ProductBr.TraceRoot
import ProductBr.LiftProducts
import ProductBr.TraceTest

noncomputable section
open Polynomial
namespace ProductBr.Form

variable {K : Type} [Field K] {μ : K} {f g : K[X]}

lemma lift_dvd {p h : K[X]} [Fact (Irreducible p)] (hm : h.Monic) (hu : μ ≠ 0)
    (he : p ∣ lift μ h) (hd : h ∣ f) : p ∣ lift μ f := by
  obtain ⟨ha,hz⟩ := lifted_root hm hu he
  obtain ⟨q,rfl⟩ := hd
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq,lift_eval _ _ ha,map_mul,hz,zero_mul,mul_zero]

theorem cofactor (hu : μ ≠ 0) (hf : f.Monic) (hg : g.Monic) :
    (¬IsCoprime (lift μ f) (lift μ g)) ↔ ¬IsCoprime f g := by
  constructor
  · intro he hc
    obtain ⟨p,_,hp,hpf,hpg⟩ := (factor_test _ _).mp he
    letI : Fact (Irreducible p) := ⟨hp⟩
    obtain ⟨u,v,h⟩ := hc
    have e := congrArg (aeval (rootTrace μ (AdjoinRoot.root p))) h
    rw [map_add,map_mul,map_mul,(lifted_root hf hu hpf).2,(lifted_root hg hu hpg).2,
      mul_zero,mul_zero,add_zero,map_one] at e
    exact zero_ne_one e
  intro hc
  obtain ⟨h,hm,hh,hf',hg'⟩ := (factor_test _ _).mp hc
  obtain ⟨p,hp,hd⟩ := lift_factor hm hh μ
  letI : Fact (Irreducible p) := ⟨hp⟩
  rintro h1
  exact hp.not_isUnit (h1.isUnit_of_dvd' (lift_dvd hm hu hd hf') (lift_dvd hm hu hd hg'))

end ProductBr.Form
