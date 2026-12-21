import ProductBr.Tilt

noncomputable section
open Real Finset Filter Topology
namespace ProductBr.Tilt

structure Profile (φ D : ℝ → ℝ) : Prop where
  grad : ∀ t, HasDerivAt φ (D t) t
  inc : StrictMono D
  cont : Continuous D

variable {φ D : ℝ → ℝ} (H : Profile φ D)
include H

lemma Profile.slopes {s t : ℝ} (h : s < t) :
    (t-s)*D s + φ s < φ t ∧ (s-t)*D t + φ t < φ s := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope φ D h
    (fun a _ => (H.grad a).continuousAt.continuousWithinAt) (fun a _ => H.grad a)
  have h1 := (H.inc hx.1).trans_eq he
  have h2 := he.symm.trans_lt (H.inc hx.2)
  constructor
  · linarith [(lt_div_iff₀ (sub_pos.mpr h)).mp h1]
  linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp h2]

lemma Profile.approach {s x : ℝ} (h : x < φ s - s*D s) :
    ∃ t u, s < t ∧ t < u ∧ x < φ t - t*D u := by
  have hc : ContinuousAt (fun t => φ t - t * D (2*t-s)) s :=
    (H.grad s).continuousAt.sub (continuousAt_id.mul
      (H.cont.continuousAt.comp (by fun_prop : ContinuousAt (fun t => 2*t-s) s)))
  have he : x < φ s - s*D (2*s-s) := by rwa [show 2*s-s = s by ring]
  have hh : ∀ᶠ t in 𝓝[>] s, x < φ t - t * D (2*t-s) :=
    (hc.tendsto.eventually (lt_mem_nhds he)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht'⟩ := (hh.and self_mem_nhdsWithin).exists
  change s < t at ht'
  exact ⟨t,2*t-s,ht',by linarith,ht⟩

end ProductBr.Tilt
