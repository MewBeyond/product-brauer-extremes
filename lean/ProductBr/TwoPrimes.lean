import ProductBr.CenterView
import ProductBr.SecondTest

noncomputable section
open Finset Real
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F)
variable {ι : Type} (L : PrimeList ι) (a : ∀ i, goodPrime (L.p i) S.Q)
variable (c : Label) (e : S.E) (v : S.V) (z : S.Ω v)
variable [Fintype ι] [DecidableEq ι] {h : ℕ} {C Y : ℝ}

lemma remainder_nn (hc : 0 ≤ C) : 0 ≤ S.remainder C := mul_nonneg hc (exp_pos _).le

omit [Fintype ι] in
lemma two_cost (hc : 0 ≤ C) (hy : 0 ≤ Y) (ht : ∀ i, L.cost i ≤ Y) (i j : ι) :
    (∑ r ∈ ({i,j} : Finset ι), C*L.cost r) ≤ 2*C*Y := by
  rw [mul_assoc]
  apply sum_budget (c:=C*Y) _ (by positivity) (fun r _ => mul_le_mul_of_nonneg_left (ht _) hc)
  by_cases he : i = j
  · subst i; simp
  simp [he]

def fluctuations (i : ι) (x : S.board L a i) :=
  S.chance L a c e v i x - S.centerMean L a c e v i

omit [Fintype ι] [DecidableEq ι] in
lemma fluctuations_le (i : ι) (x : S.board L a i) :
    |S.fluctuations L a c e v i x| ≤ 1 := by
  unfold fluctuations
  have ha := S.chance_range L a c e v i x
  have hb := S.mean_range L a c e v i
  rw [abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem two_primes (geo : S.Level h C) (hk : 1 ≤ h) (hc : 0 ≤ C)
    (hy : 0 ≤ Y) (ht : ∀ i, L.cost i ≤ Y) (i j : ι) :
    |S.P.E (fun x => S.fluctuations L a c e v i (S.actual L a i x) *
        S.fluctuations L a c e v j (S.actual L a j x)) -
      (Law.family (S.bench L a)).E (fun y =>
        S.fluctuations L a c e v i (S.ideal L a i (y i)) *
        S.fluctuations L a c e v j (S.ideal L a j (y j)))| ≤
      S.remainder C * exp (2*C*Y) := by
  refine (geo L a {i,j} {v} (by simpa) (fun x =>
    S.fluctuations L a c e v i (x i) * S.fluctuations L a c e v j (x j)) ?_ ?_).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (two_cost L hc hy ht i j)) (S.remainder_nn hc))
  · intro x y he
    simp only [fluctuations,chance,he i (by simp) v (by simp),he j (by simp) v (by simp)]
  intro x
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul (S.fluctuations_le L a c e v i (x i))
    (S.fluctuations_le L a c e v j (x j)) (abs_nonneg _) zero_le_one

end ProductBr.Study
