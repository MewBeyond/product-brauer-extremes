import ProductBr.Align

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ : K}

def fixed (g : J.Sim μ) : Submodule K V := LinearMap.eqLocus g.e.toLinearMap LinearMap.id

lemma mem_fixed (g : J.Sim μ) {x : V} : x ∈ fixed g ↔ g.e x = x := Iff.rfl

def fullFix (g : J.Sim μ) := ∀ x, (∀ z ∈ fixed g, J.B x z = 0) → x ∈ fixed g

variable [Fintype K] [Fintype V]

theorem enlarge (g : J.Sim μ) :
    ∃ f : J.Sim μ, LinearMap.det f.e.toLinearMap = LinearMap.det g.e.toLinearMap ∧
    fullFix f := by
  classical
  let c := LinearMap.det g.e.toLinearMap
  let s := univ.filter fun h : J.Sim μ => LinearMap.det h.e.toLinearMap = c
  let good := fun h : J.Sim μ => univ.filter fun z => z ∈ fixed h
  have hs : s.Nonempty := ⟨g,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨f,hf,hmax⟩ := exists_max_image s (fun h => (good h).card) hs
  have hd := (mem_filter.mp hf).2
  refine ⟨f,hd,?_⟩
  intro x hx
  by_contra hn
  have hn' : f.e x ∉ fixed f := fun he => hn (f.e.injective ((mem_fixed _).mp he))
  have he : ∀ z ∈ fixed f, J.B (f.e x) z = J.B x z := by
    intro z hz
    have e := f.sim x z
    rw [(mem_fixed _).mp hz,hx z hz,mul_zero] at e
    exact e.trans (hx z hz).symm
  obtain ⟨k,hk,hk',hu⟩ := J.align hn' hn he
  have hsub : good f ⊂ good (f.post k) := by
    constructor
    · intro z hz
      have ha := (mem_filter.mp hz).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change k.e (f.e z) = z
      rw [(mem_fixed _).mp ha,hu _ ha]
    intro hc
    exact hn (mem_filter.mp (hc (mem_filter.mpr ⟨mem_univ _,hk'⟩))).2
  apply (card_lt_card hsub).not_ge
  apply hmax
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change LinearMap.det (k.e.toLinearMap.comp f.e.toLinearMap) = c
  rw [LinearMap.det_comp,hk,one_mul,hd]

omit [Fintype K] [Fintype V] in
theorem fullFix.difference {f : J.Sim μ} (h : fullFix f) (y : V) :
    f.e y - μ • y ∈ fixed f := by
  apply h
  intro x hx
  rw [J.sub,J.smul]
  have e := f.sim y x
  rw [(mem_fixed _).mp hx] at e
  exact sub_eq_zero.mpr e

end ProductBr.Form
