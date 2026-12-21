import ProductBr.Study

noncomputable section
open Finset Real
namespace ProductBr.Study

open scoped Classical

variable {d F : ℕ} (S : Study d F)

theorem zero_hit (e : S.E) (x : S.sample) (h : S.res e x = 0)
    {p : ℕ} (hp : goodPrime p S.Q) : S.localHit p hp none e x := by
  let Z := S.site p hp
  exact Surface.coincidence (Z.multiplier hp) (Z.reduction _ (x (S.graph.l e)))
    (Z.reduction _ (x (S.graph.r e))) h

theorem divides (e : S.E) (x : S.sample) (h : S.res e x ≠ 0)
    {p : ℕ} (hp : goodPrime p S.Q) :
    S.localHit p hp none e x ↔ p ∣ S.B e x := by
  let Z := S.site p hp
  exact Surface.divisor (Z.multiplier hp) (Z.reduction _ (x (S.graph.l e)))
    (Z.reduction _ (x (S.graph.r e))) _ _ (by have := S.hQ; omega)
      S.faithful (S.formula e _ _) h

theorem local_iff (e : S.E) (x : S.sample) (h : S.res e x ≠ 0)
    {p : ℕ} (hp : goodPrime p S.Q) (c : Label) :
    S.localHit p hp c e x ↔ p ∈ S.factors c e x := by
  have hb := (S.size_order e x h).1
  have ht := S.divides e x h hp
  cases c with
  | none => simp [factors,Nat.mem_primeFactors,hp.1,hb.ne',ht]
  | some b =>
    simp only [factors,mem_filter,Nat.mem_primeFactors]
    exact ⟨fun he => ⟨⟨hp.1,ht.mp (Profile.hits_total _ _ _ he),hb.ne'⟩,h,hp,he⟩,
      fun hh => hh.2.2.choose_spec⟩

variable {ι : Type} [Fintype ι] (L : PrimeList ι) (a : ∀ i, goodPrime (L.p i) S.Q)

def count (c : Label) (e : S.E) (x : S.sample) : ℝ :=
  ∑ i, bit (S.localHit (L.p i) (a i) c e x)

theorem count_bound {Y : ℝ} {F₀ : ℕ} (hy : 0 < Y) (cov : L.Covers F₀ Y)
    (c : Label) (e : S.E) (x : S.sample) (h : S.res e x ≠ 0) :
    |S.W c e x - S.count L a c e x| ≤ F₀ + 5 * (d:ℝ)^2 * log S.Q / Y := by
  have hf : S.factors c e x ⊆ (S.B e x).primeFactors := by
    cases c
    · exact Subset.rfl
    exact filter_subset _ _
  obtain ⟨hp,hu⟩ := S.size_order e x h
  unfold count W
  simp_rw [S.local_iff e x h]
  refine (L.omission cov hy hp hf).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hy.le))
  have ht := Real.log_le_log (show 0 < (S.B e x:ℝ) by exact_mod_cast hp)
    (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,← sq] at ht
  exact ht

end ProductBr.Study
