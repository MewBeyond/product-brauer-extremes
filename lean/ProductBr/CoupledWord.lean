import ProductBr.Link
import ProductBr.Observed

noncomputable section
open Finset Real ProductBr.Window
namespace ProductBr

open scoped Classical

def tally {κ ι : Type} [Fintype ι] (x : ι → Finset κ) (j : κ) :=
  ∑ i, bit (j ∈ x i)

def successes {ι : Type} [Fintype ι] (x : ι → Bool) := ∑ i, bit (x i = true)

namespace Study

variable {d F : ℕ} (S : Study d F)
variable {C : ℝ} {u h : ℕ}
variable {κ : Type} [Fintype κ] {rho : ℝ} (B : Columns κ S.E rho)

def values (x : S.sample) (j : κ) := S.W (B.kind j) (B.edge j) x

theorem coupled (hw : Valid S.Q F C u) (geo : S.Level h C) (hh : 2 ≤ h)
    (hn : 2 * Fintype.card κ ≤ h) (hk : 4*Fintype.card κ*(d:ℝ) ≤ C) :
    Link S.P (Law.family (S.reference B C u)) (S.values B) tally
      (loss d F C u) (Fintype.card κ * zeroPrice S.Q d C + price S.Q C u) := by
  have h1 : Link S.P (S.P.map (S.observed B C u)) (S.values B) tally
      (loss d F C u) (Fintype.card κ * zeroPrice S.Q d C) := by
    apply Link.observe
    simp only [tally,S.observed_sum,values]
    exact S.joint_drop B hw geo hh
  simpa only [add_zero] using h1.chain
    (Link.match_law (S.word_variation B hw geo hn hk) tally)

theorem coupled_center (c : Label) (e : S.E) (v : S.V) (z : S.Ω v)
    (hv : v ∈ S.graph.ends e) (hw : Valid S.Q F C u)
    (geo : S.Level h C) (hn : 2 ≤ h) (hk : 4*(d:ℝ) ≤ C) :
    Link S.P (Law.family (S.coin c e v z C u))
      (fun x (_ : Unit) => S.W c e (Function.update x v z))
      (fun x _ => successes x)
      (loss d F C u) (zeroPrice S.Q d C + price S.Q C u) := by
  have h1 : Link S.P (S.P.map (S.fixedSample c e v z C u))
      (fun x (_ : Unit) => S.W c e (Function.update x v z)) (fun x _ => successes x)
      (loss d F C u) (zeroPrice S.Q d C) := by
    apply Link.observe
    simp only [successes,S.fixed_sum,exists_const]
    exact S.fixed_drop hw geo hn c z hv
  simpa only [add_zero] using h1.chain
    (Link.match_law (S.fixed_variation c e v z hv hw geo hn hk) (fun x _ => successes x))

end Study

end ProductBr
