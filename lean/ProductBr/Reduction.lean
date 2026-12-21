import ProductBr.Weil
import ProductBr.TraceTest
import ProductBr.Profile

noncomputable section
open Finset
namespace ProductBr.Surface

variable {A I H : Type} [CommRing A] [Fintype I] [Fintype H]
  {σ : A →+* ℂ} {Q B : ℕ} {a : I → A} {b : H → A}
  {K L : Type} [Field K] [Field L] [Fintype K] {μ : K}
  {π : K →+* L} {ρ : A →+* L}
  {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
  [Fintype V] [Fintype W] {J : Form K V} {J' : Form K W} {F : J.Sim μ} {G : J'.Sim μ}

lemma reduced (hμ : μ ≠ 0) (h : Form.Realizes F π (fun i => ρ (a i)))
    (h' : Form.Realizes G π (fun j => ρ (b j))) :
    Profile.hits μ none (Form.profile F) (Form.profile G) ↔ ρ (cross a b) = 0 := by
  rw [Form.hits_total F G hμ,h.common hμ h',cross_map,cross_zero]

lemma coincidence (hμ : μ ≠ 0) (h : Form.Realizes F π (fun i => ρ (a i)))
    (h' : Form.Realizes G π (fun j => ρ (b j))) (hz : cross a b = 0) :
    Profile.hits μ none (Form.profile F) (Form.profile G) :=
  (reduced hμ h h').mpr (by rw [hz,map_zero])

theorem divisor {p : ℕ} [CharP L p] (hμ : μ ≠ 0)
    (h : Form.Realizes F π (fun i => ρ (a i))) (h' : Form.Realizes G π (fun j => ρ (b j)))
    (U : Weil σ Q a) (V' : Weil σ Q b) (hq : 0 < Q) (hi : Function.Injective σ)
    (atp : ArtinTate U V' B) (hn : cross a b ≠ 0) :
    Profile.hits μ none (Form.profile F) (Form.profile G) ↔ p ∣ B := by
  have he := congrArg ρ (order U V' hq hi atp hn)
  rw [map_natCast,map_pow] at he
  rw [reduced hμ h h',← CharP.cast_eq_zero_iff L p,he,sq_eq_zero_iff]

theorem mark (hμ : μ ≠ 0) (h : Form.Realizes F π (fun i => ρ (a i)))
    (h' : Form.Realizes G π (fun j => ρ (b j))) (c : Bool) :
    Profile.hits μ (some c) (Form.profile F) (Form.profile G) ↔
      ∃ t, (∃ i, ρ (a i) = π t) ∧ (∃ j, ρ (b j) = π t) ∧ Quadratic.mark c μ t := by
  simp [Profile.hits,Profile.primary,Profile.accepts,Form.profile,h.linear hμ,h'.linear hμ]

end ProductBr.Surface
