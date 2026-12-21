import ProductBr.TwoPrimes

noncomputable section
open Finset Real
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F)
variable {ι : Type} (L : PrimeList ι) (a : ∀ i, goodPrime (L.p i) S.Q)
variable (c : Label) (e : S.E) (v : S.V) (z : S.Ω v)

variable [Fintype ι] [DecidableEq ι] {h : ℕ} {C Y : ℝ}

theorem center_model (hv : v ∈ S.graph.ends e) :
    (Law.family (S.bench L a)).E (fun y =>
      (∑ i, S.fluctuations L a c e v i (S.ideal L a i (y i)))^2) ≤
      32*(d:ℝ)^2 := by
  let f := fun i y => S.chance L a c e v i (S.ideal L a i y)
  refine (Law.centered (S.bench L a) f).trans_le ?_
  have hb : ∀ i, (S.bench L a i).variance (f i) ≤
      (4*(d:ℝ))^2 * ((L.norm i)⁻¹)^2 := by
    intro i
    rw [Law.variance_eq,← mul_pow, ← div_eq_mul_inv]
    exact (sub_le_self _ (sq_nonneg _)).trans (Law.upper _ (fun y =>
      pow_le_pow_left₀ (S.chance_range L a c e v i _).1 (S.chance_bound L a c e v hv i y) 2))
  refine (sum_le_sum (s:=univ) (fun i _ => hb i)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (L.squares univ) (sq_nonneg _)).trans (by nlinarith)

def centerError (C Y : ℝ) := S.remainder C * exp ((2+2*C)*Y)

omit [DecidableEq ι] in
lemma transfer_cost (hc : 0 ≤ C) (ht : ∀ i, L.cost i ≤ Y) :
    (Fintype.card ι:ℝ)^2 * (S.remainder C * exp (2*C*Y)) ≤ S.centerError C Y := by
  have hn : (Fintype.card ι:ℝ) ≤ exp Y := by
    simpa using L.count (s:=univ) (R:=Y) (fun i _ => ht i)
  have hr := S.remainder_nn hc
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
    (by positivity : 0 ≤ S.remainder C * exp (2*C*Y))).trans_eq ?_
  rw [centerError,add_mul,exp_add,two_mul Y,exp_add]
  ring

def central := ∑ i, S.centerMean L a c e v i
def localSum := ∑ i, S.given L a c e v z i

theorem center_squared (geo : S.Level h C) (hk : 1 ≤ h) (hc : 0 ≤ C)
    (hy : 0 ≤ Y) (ht : ∀ i, L.cost i ≤ Y) (hv : v ∈ S.graph.ends e) :
    (S.U v).E (fun w => (S.localSum L a c e v w - S.central L a c e v)^2) ≤
      32*(d:ℝ)^2 + S.centerError C Y := by
  let f := fun i x => S.fluctuations L a c e v i (S.actual L a i x)
  let g := fun i (y : ∀ j, S.player L a j) => S.fluctuations L a c e v i (S.ideal L a i (y i))
  have he := Law.second_transfer S.P (Law.family (S.bench L a)) f g
    (S.two_primes L a c e v geo hk hc hy ht)
  refine le_trans (le_of_eq ?_) (he.trans (add_le_add (S.center_model L a c e v hv)
    (S.transfer_cost L hc ht)))
  simp only [f,fluctuations,chance_actual,sum_sub_distrib]
  exact (Law.family_eval S.U v (fun w =>
    (S.localSum L a c e v w - S.central L a c e v)^2)).symm

end ProductBr.Study
