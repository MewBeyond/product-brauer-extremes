import ProductBr.Restriction
import ProductBr.TraceTest
import ProductBr.Profile
import ProductBr.PrimeList
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Real Finset
namespace ProductBr

namespace Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ : K}
  [Fintype V] [Fintype K]

lemma same_profile {g h : J.Sim μ}
    (hc : g.e.toLinearMap.charpoly = h.e.toLinearMap.charpoly) : profile g = profile h := by
  have a : linearSet g = linearSet h :=
    Finset.ext fun _ => by rw [in_linear,in_linear,linear_test,linear_test,hc]
  have b : highSet g = highSet h :=
    Finset.ext fun _ => by rw [in_high,in_high,hc]
  simp only [profile,a,b]

end Form

namespace PrimeList

variable {ι : Type} (L : PrimeList ι)

def sub (s : Finset ι) : PrimeList s where
  p i := L.p i
  prime i := L.prime i
  inj _ _ h := Subtype.ext (L.inj h)

def modulus [Fintype ι] := ∏ i, L.p i

lemma price {Q : ℕ} (hq : 0 < Q) (s : Finset ι) (C : ℝ) :
    C * ((L.sub s).modulus:ℝ)^C / √Q =
      C * exp (-(log Q)/2) * exp (∑ j ∈ s, C * L.cost j) := by
  have hp : ∀ i, 0 < (L.p i:ℝ) := fun i => Nat.cast_pos.mpr (L.prime i).pos
  have hp' : 0 < ((L.sub s).modulus:ℝ) := by
    rw [modulus,Nat.cast_prod]
    exact prod_pos (fun _ _ => hp _)
  rw [rpow_def_of_pos hp',modulus,Nat.cast_prod,log_prod univ (fun j => ((L.sub s).p j:ℝ)) (fun j _ => (hp j).ne')]
  have he : (∑ j : s, log ((L.sub s).p j)) = ∑ j ∈ s, L.cost j := sum_attach s L.cost
  rw [he,← mul_sum, sqrt_eq_rpow,rpow_def_of_pos (Nat.cast_pos.mpr hq),div_eq_mul_inv,
    ← exp_neg,neg_div,mul_one_div,mul_comm _ C]
  ring

end PrimeList

end ProductBr
