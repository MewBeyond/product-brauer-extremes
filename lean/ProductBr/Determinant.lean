import ProductBr.RootProduct

noncomputable section
open Finset Polynomial
namespace ProductBr.Sylvester

variable {R S : Type} [CommRing R] [CommRing S] {I H : Type} [Fintype I] [Fintype H]

lemma change_ring (φ : R →+* S) (f g : R[X]) (m n : ℕ) :
    φ (resultant f g m n) = resultant (f.map φ) (g.map φ) m n := by
  rw [resultant,resultant,RingHom.map_det]
  congr 1
  ext i j
  change φ (sylvester f g m n i j) = _
  refine Fin.addCases (m:=n) (n:=m) ?_ ?_ j
  · intro j; simp [sylvester,coeff_map,apply_ite φ]
  intro j; simp [sylvester,coeff_map,apply_ite φ]

lemma embed (φ : R →+* S) (hi : Function.Injective φ) (f g : R[X]) :
    φ (resultant f g) = resultant (f.map φ) (g.map φ) := by
  rw [change_ring,natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi]

lemma reverse (a : I → R) (b : H → R) :
    Surface.cross b a = (-1:R) ^ (Fintype.card I * Fintype.card H) * Surface.cross a b := by
  rw [Surface.cross,Surface.cross,Finset.prod_comm]
  simp_rw [show ∀ i j, b j - a i = (-1:R)*(a i - b j) from fun _ _ => by ring]
  simp only [prod_mul_distrib,prod_const,card_univ,← pow_mul,Nat.mul_comm (Fintype.card H)]

lemma root_square [Nontrivial R] (a : I → R) (b : H → R) :
    resultant (poly a) (poly b) ^ 2 = Surface.cross a b ^ 2 := by
  rw [root_product,reverse,mul_pow,← pow_mul,Nat.mul_comm _ 2,pow_mul]
  norm_num

end ProductBr.Sylvester
