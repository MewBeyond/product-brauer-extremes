import ProductBr.TwoPrimes
import Mathlib.NumberTheory.Bertrand

noncomputable section
open Finset Real
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F)

variable {h p : ℕ} {C : ℝ}

theorem fixed_auxiliary (geo : S.Level h C) (hk : 2 ≤ h)
    (e : S.E) (v : S.V) (z : S.Ω v) (hv : v ∈ S.graph.ends e)
    (hp : goodPrime p S.Q) :
    S.P.pr (fun x => S.res e (Function.update x v z) = 0) ≤
      4*d/p + S.remainder C * exp (C*log p) := by
  let L : PrimeList Unit := ⟨fun _ => p,fun _ => hp.1,fun _ _ _ => rfl⟩
  let a : ∀ i, goodPrime (L.p i) S.Q := fun _ => hp
  let f := S.frozen L a none e v z
  have hh := S.frozen_levels L a none e v z geo hk {()} (fun x => bit (x () = true))
    (fun _ _ he => congrArg (fun b => bit (b = true)) (he () (mem_singleton_self _)))
    (fun _ => by rw [abs_of_nonneg (bit_nn _)]; exact bit_le _)
  rw [sum_singleton,Law.family_eval (S.model L a f) () (fun b => bit (b = true)), data,Law.map_E] at hh
  refine (S.P.pr_mono (B:=fun x => f () (S.actual L a () x) = true) ?_).trans ?_
  · intro x hx
    exact (S.frozen_actual L a none e v z () x).mpr (S.zero_hit e _ hx hp)
  exact (sub_le_iff_le_add'.mp (abs_le.mp hh).2).trans
    (add_le_add (S.given_bound L a none e v z hv ()) le_rfl)

lemma pick_prime {R : ℝ} (hr : 1 ≤ R) (hl : (F:ℝ) ≤ exp R) :
    ∃ p, goodPrime p S.Q ∧ exp R < p ∧ log p ≤ 2*R := by
  have ht : 2 ≤ exp R := by linarith [add_one_le_exp R]
  have hn : 1 ≤ ⌊exp R⌋₊ := Nat.le_floor (by norm_num; linarith)
  obtain ⟨p,hp,hlp,hup⟩ := Nat.exists_prime_lt_and_le_two_mul _ (by omega : ⌊exp R⌋₊ ≠ 0)
  have he : exp R < p := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hlp)
  have hF : F < p := by exact_mod_cast hl.trans_lt he
  refine ⟨p,S.large p hp hF,he,(log_le_iff_le_exp ((exp_pos R).trans he)).mpr ?_⟩
  rw [two_mul,exp_add]
  exact (Nat.cast_le.mpr hup).trans (by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul ht (Nat.floor_le (exp_pos _).le) (by positivity) (exp_pos _).le)

def zeroCost (C R : ℝ) := 4*d*exp (-R) + S.remainder C * exp (C*(2*R))

theorem fixed_zero (geo : S.Level h C) (hk : 2 ≤ h)
    (e : S.E) (v : S.V) (z : S.Ω v) (hv : v ∈ S.graph.ends e)
    (hc : 0 ≤ C) {R : ℝ} (hr : 1 ≤ R) (hl : (F:ℝ) ≤ exp R) :
    S.P.pr (fun x => S.res e (Function.update x v z) = 0) ≤ S.zeroCost C R := by
  obtain ⟨p,hp,h1,h2⟩ := S.pick_prime hr hl
  refine (S.fixed_auxiliary geo hk e v z hv hp).trans ?_
  rw [zeroCost,exp_neg,← div_eq_mul_inv]
  exact add_le_add (div_le_div_of_nonneg_left (by positivity) (exp_pos R) h1.le)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h2 hc)) (S.remainder_nn hc))

theorem zero (geo : S.Level h C) (hk : 2 ≤ h)
    (e : S.E) (hc : 0 ≤ C) {R : ℝ} (hr : 1 ≤ R) (hl : (F:ℝ) ≤ exp R) :
    S.P.pr (fun x => S.res e x = 0) ≤ S.zeroCost C R := by
  rw [P,Law.pr_condition S.U (S.graph.l e)]
  exact Law.upper _ fun z => S.fixed_zero geo hk e _ z (by simp) hc hr hl

end ProductBr.Study
