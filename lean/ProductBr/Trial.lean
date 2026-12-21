import ProductBr.Unfrozen
import ProductBr.Auxiliary
import ProductBr.CenterVariance
import ProductBr.Budget

noncomputable section
open Finset Real ProductBr.Window
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F)
variable {C : ℝ} {u h : ℕ}

abbrev rows (C : ℝ) (u : ℕ) := Index S.Q F C u
abbrev sieveList (C : ℝ) (u : ℕ) := primes S.Q F C u

def usable (C : ℝ) (u : ℕ) (i : S.rows C u) :
    goodPrime ((S.sieveList C u).p i) S.Q :=
  S.large _ ((S.sieveList C u).prime i) (lower i).1

def subtotal (C : ℝ) (u : ℕ) := S.count (S.sieveList C u) (S.usable C u)

lemma drop (hw : Valid S.Q F C u) (c : Label) (e : S.E) (x : S.sample)
    (hn : S.res e x ≠ 0) :
    |S.W c e x - S.subtotal C u c e x| ≤ loss d F C u := by
  have h1 := S.count_bound (S.sieveList C u) (S.usable C u)
    hw.pos (covers S.Q F C u) c e x hn
  rwa [mul_div_assoc, hw.cost] at h1

lemma one_error (hw : Valid S.Q F C u) :
    S.zeroCost C (top S.Q C) ≤ zeroPrice S.Q d C := by
  apply add_le_add le_rfl
  apply hw.error
  have ht := hw.ht
  nlinarith [mul_nonneg (by linarith [hw.hc] : 0 ≤ C) (zero_le_one.trans ht)]

lemma center_error (hw : Valid S.Q F C u) :
    S.centerError C (length S.Q C u) ≤ residual S.Q C := by
  apply hw.error
  exact mul_le_mul (by linarith [hw.hc]) hw.width hw.pos.le (by linarith [hw.hc])

lemma fixed_drop (hw : Valid S.Q F C u) (geo : S.Level h C) (hk : 2 ≤ h)
    (c : Label) {e : S.E} {v : S.V} (z : S.Ω v) (hv : v ∈ S.graph.ends e) :
    S.P.pr (fun x => loss d F C u < |S.W c e (Function.update x v z) -
      S.subtotal C u c e (Function.update x v z)|) ≤ zeroPrice S.Q d C := by
  refine (S.P.pr_mono ?_).trans ((S.fixed_zero geo hk e v z hv
    (zero_le_one.trans hw.hc) hw.ht hw.large).trans (S.one_error hw))
  exact fun _ hx => by_contra fun hn => not_lt_of_ge (S.drop hw c e _ hn) hx

variable {κ : Type} [Fintype κ] {rho : ℝ} (B : Columns κ S.E rho)

lemma joint_drop (hw : Valid S.Q F C u) (geo : S.Level h C) (hk : 2 ≤ h) :
    S.P.pr (fun x => ∃ j, loss d F C u <
      |S.W (B.kind j) (B.edge j) x - S.subtotal C u (B.kind j) (B.edge j) x|) ≤
    Fintype.card κ * zeroPrice S.Q d C := by
  have hc := zero_le_one.trans hw.hc
  refine (S.P.pr_mono ?_).trans (S.P.union_bound (s:=univ)
    (A:=fun j x => S.res (B.edge j) x = 0) (by simp)
    (by unfold zeroPrice Window.residual; positivity)
    (fun j _ => (S.zero geo hk _ hc hw.ht hw.large).trans (S.one_error hw)))
  rintro x ⟨j,hj⟩
  exact ⟨j,mem_univ _,by_contra fun hn => not_lt_of_ge (S.drop hw _ _ x hn) hj⟩

end ProductBr.Study
