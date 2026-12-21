import ProductBr.DualVector
import ProductBr.TransDet

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (J : Form K V)
  [Fintype K] [Fintype V]

lemma align {S : Submodule K V} {x y : V} (hx : x ∉ S) (hy : y ∉ S)
    (he : ∀ z ∈ S, J.B x z = J.B y z) :
    ∃ k : J.Sim 1, LinearMap.det k.e.toLinearMap = 1 ∧ k.e x = y ∧ ∀ z ∈ S, k.e z = z := by
  by_cases h : J.B y x = 0
  · obtain ⟨u,h1,h2,h3⟩ := J.shared hx hy
    obtain ⟨r,dr,hr,hr'⟩ := J.direct_special (x:=x) (y:=x+u) (by rw [J.add,J.alt,zero_add]; exact h1)
    obtain ⟨s,ds,hs,hs'⟩ := J.direct_special (x:=x+u) (y:=y)
      (by rw [J.addR,h,zero_add,J.skew]; exact neg_ne_zero.mpr h2)
    refine ⟨r.post s,?_,?_,?_⟩
    · change LinearMap.det (s.e.toLinearMap.comp r.e.toLinearMap) = _
      rw [LinearMap.det_comp,dr,ds,one_mul]
    · change s.e (r.e x) = y
      rw [hr,hs]
    intro z hz
    change s.e (r.e z) = z
    have hm : J.B (x+u) z = J.B x z := by rw [J.add,h3 z hz,add_zero]
    rw [hr' z hm.symm,hs' z (hm.trans (he z hz))]
  obtain ⟨k,dk,hk,hi⟩ := J.direct_special h
  exact ⟨k,dk,hk,fun z hz => hi z (he z hz)⟩

end ProductBr.Form
