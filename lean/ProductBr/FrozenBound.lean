import ProductBr.RealPolynomial
import ProductBr.CommonFactor

noncomputable section
open Polynomial Finset Module UniqueFactorizationMonoid
namespace ProductBr.Form

variable {K : Type} [Field K]

lemma factors_degree (t : Multiset K[X]) (h : ∀ p ∈ t, Irreducible p) :
    t.card ≤ t.prod.natDegree := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons p t ih =>
    have hp := h p (Multiset.mem_cons_self _ _)
    have ht := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have hn : t.prod ≠ 0 := Multiset.prod_ne_zero (fun he => (ht 0 he).ne_zero rfl)
    rw [Multiset.card_cons,Multiset.prod_cons,natDegree_mul hp.ne_zero hn,add_comm]
    exact Nat.add_le_add (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)) (ih ht)

variable {V : Type} [AddCommGroup V] [Module K V] [Fintype K] [Fintype V]
    [NeZero (2:K)] {J : Form K V} {μ : K} [Nonempty (J.Sim μ)]
    {g : ℕ} (hu : μ ≠ 0) (hd : finrank K V = 2*g)

/-- Any prescribed nonzero polynomial is allowed, with multiple factors
counted only once for the union. -/
theorem frozen (f : K[X]) (hf : f ≠ 0) :
    (Law.uniform (J.Sim μ)).pr (fun F => ¬IsCoprime f (tracePoly F hu hd)) ≤
      f.natDegree / ((Fintype.card K:ℝ)-1) := by
  classical
  let s := normalizedFactors f
  let q : ℝ := Fintype.card K
  have hp : 1 < q := by
    unfold q
    exact_mod_cast (Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial K))
  have hs : s.toFinset.card ≤ f.natDegree := by
    refine (Multiset.toFinset_card_le _).trans ((factors_degree s ?_).trans
      (natDegree_le_of_dvd (prod_normalizedFactors hf).dvd hf))
    exact fun p h => ((Polynomial.mem_normalizedFactors_iff hf).mp h).1
  let P := Law.uniform (J.Sim μ)
  let A := fun p (F : J.Sim μ) => p ∣ tracePoly F hu hd
  refine le_trans (P.pr_mono ?_) ((P.union s.toFinset A).trans ?_)
  · intro F hit
    obtain ⟨p,hm,hp,hf',hd'⟩ := (factor_test _ _).mp hit
    exact ⟨p,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_normalizedFactors_iff hf).mpr ⟨hp,hm,hf'⟩),hd'⟩
  calc
    _ ≤ ∑ _p ∈ s.toFinset, 1/(q-1) := by
      apply sum_le_sum
      intro p hp'
      have e := (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hp')
      have hh : 1 ≤ p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible e.1)
      refine le_trans (target hu hd p e.2.1 e.1) (one_div_le_one_div_of_le (by linarith) ?_)
      exact sub_le_sub (le_self_pow₀ hp.le (show p.natDegree ≠ 0 by omega)) le_rfl
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by change 0 ≤ q - 1; linarith)

end ProductBr.Form
