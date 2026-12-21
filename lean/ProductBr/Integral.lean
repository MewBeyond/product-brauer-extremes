import ProductBr.Determinant

noncomputable section
open Finset Polynomial
namespace ProductBr.Surface

variable {A I H : Type} [CommRing A] [Fintype I] [Fintype H] {σ : A →+* ℂ}
  {Q B : ℕ} {a : I → A} {b : H → A} {f g : ℤ[X]}

def Lists (a : I → A) (f : ℤ[X]) : Prop := f.map (Int.castRingHom A) = Sylvester.poly a

lemma Lists.push (h : Lists a f) {S : Type} [CommRing S] (ρ : A →+* S) :
    f.map (Int.castRingHom S) = Sylvester.poly (fun i => ρ (a i)) := by
  have r := congrArg (Polynomial.map ρ) h
  rw [Polynomial.map_map, RingHom.ext_int (ρ.comp (Int.castRingHom A)) (Int.castRingHom S)] at r
  simpa only [Sylvester.poly,Polynomial.map_prod, Polynomial.map_sub,map_X,map_C] using r

lemma Lists.test (h : Lists a f) {K L : Type} [Field K] [Field L] (ιK : K →+* L)
    (ρ : A →+* L) (t : K) :
    (f.map (Int.castRingHom K)).IsRoot t ↔ ∃ i, ρ (a i) = ιK t := by
  rw [← isRoot_map_iff ιK.injective,Polynomial.map_map,RingHom.ext_int (ιK.comp (Int.castRingHom K)) (Int.castRingHom L),h.push ρ]
  simp [IsRoot.def,Sylvester.poly,eval_prod,prod_eq_zero_iff,sub_eq_zero]
  exact exists_congr fun _ => eq_comm

lemma Lists.result (ha : Lists a f) (hb : Lists b g) (σ : A →+* ℂ) :
    ((resultant g f:ℤ):ℂ) = σ (cross a b) := by
  change Int.castRingHom ℂ (resultant g f) = _
  rw [Sylvester.embed _ (show Function.Injective (Int.castRingHom ℂ) from
    Int.cast_injective), ha.push σ,hb.push σ,Sylvester.root_product,cross_map]

lemma Lists.detect (ha : Lists a f) (hb : Lists b g) (hi : Function.Injective σ) :
    resultant g f = 0 ↔ cross a b = 0 := by
  rw [← Int.cast_eq_zero (α:=ℂ),ha.result hb σ,map_eq_zero_iff σ hi]

theorem integral_order (U : Weil σ Q a) (V : Weil σ Q b) (hq : 0 < Q)
    (hi : Function.Injective σ) (atp : ArtinTate U V B)
    (ha : Lists a f) (hb : Lists b g) (h : resultant g f ≠ 0) :
    (B:ℤ) = resultant g f ^ 2 ∧ (B:ℤ) = resultant f g ^ 2 := by
  have he := congrArg σ (order U V hq hi atp (mt (ha.detect hb hi).mpr h))
  rw [map_natCast,map_pow,cross_map] at he
  constructor
  · apply Int.cast_injective (α:=ℂ)
    rw [Int.cast_natCast,Int.cast_pow,ha.result hb σ,cross_map]
    exact he
  apply Int.cast_injective (α:=ℂ)
  rw [Int.cast_natCast,Int.cast_pow,hb.result ha σ,cross_map,Sylvester.reverse,
    mul_pow,← pow_mul,Nat.mul_comm _ 2,pow_mul]
  simpa using he

theorem genus_one (a b : ℤ)
    (U : Weil σ Q (fun _ : Unit => (a:A))) (V : Weil σ Q (fun _ : Unit => (b:A)))
    (hq : 0 < Q) (hi : Function.Injective σ) (atp : ArtinTate U V B) (hab : a ≠ b) :
    (B:ℤ) = (a-b)^2 := by
  have hn : cross (fun _ : Unit => (a:A)) (fun _ : Unit => (b:A)) ≠ 0 := by
    intro he
    have h := congrArg σ he
    simp [cross] at h
    exact hab (Int.cast_injective (α:=ℂ) (sub_eq_zero.mp h))
  have e := congrArg σ (order U V hq hi atp hn)
  apply Int.cast_injective (α:=ℂ)
  simpa [cross] using e

end ProductBr.Surface
