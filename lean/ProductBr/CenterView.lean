import ProductBr.Fixed

noncomputable section
open Finset Real
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F)
variable {ι : Type} (L : PrimeList ι) (a : ∀ i, goodPrime (L.p i) S.Q)
variable (c : Label) (e : S.E) (v : S.V) (z : S.Ω v)

lemma given_nn (i : ι) : 0 ≤ S.given L a c e v z i := Law.pr_nn _ _

lemma chance_range (i : ι) (x : S.board L a i) :
    0 ≤ S.chance L a c e v i x ∧ S.chance L a c e v i x ≤ 1 :=
  ⟨Law.pr_nn _ _,Law.pr_le _ _⟩

lemma chance_bound (hv : v ∈ S.graph.ends e) (i : ι) (x : S.player L a i) :
    S.chance L a c e v i (S.ideal L a i x) ≤ 4*d/L.norm i := by
  let Z := S.site _ (a i)
  refine le_trans (le_of_eq ?_) (S.graph.center_bound Z.ideal
    (Z.regular (a i) S.hd S.bounded) hv (x v) c S.Q)
  exact Law.pr_cong _ fun y => S.ideal_inserted L a c e v i y (x v)

def centerMean (i : ι) : ℝ :=
  (S.bench L a i).E (fun x => S.chance L a c e v i (S.ideal L a i x))

lemma mean_range (i : ι) :
    0 ≤ S.centerMean L a c e v i ∧ S.centerMean L a c e v i ≤ 1 :=
  ⟨Law.nonneg _ (fun _ => (S.chance_range L a c e v i _).1),
    Law.upper _ (fun _ => (S.chance_range L a c e v i _).2)⟩

theorem center_main (i : ι) :
    |S.centerMean L a c e v i - density c / L.norm i| ≤ 20*(d:ℝ)^2 / L.norm i^2 := by
  let Z := S.site _ (a i)
  have he : S.centerMean L a c e v i =
      (Law.family Z.dist).pr (S.graph.event Z.ideal S.Q c e) := by
    rw [Law.pr_condition Z.dist v, ← Law.family_eval Z.dist v]
    apply Law.cong
    intro x
    exact Law.pr_cong _ fun y => S.ideal_inserted L a c e v i y (x v)
  rw [he]
  exact S.graph.density_bound Z.ideal (by exact_mod_cast Z.size)
    (Z.multiplier (a i)) (Z.regular (a i) S.hd S.bounded) c e

variable [Fintype ι]

theorem center_sum {Y : ℝ} {F₀ : ℕ} (hY : 1 ≤ Y) (ht : ∀ i, L.cost i ≤ Y)
    (hall : L.Covers F₀ Y) :
    |(∑ i, S.centerMean L a c e v i) - density c * log Y| ≤
      40*(d:ℝ)^2 + F₀ + 12 := by
  have h1 : |(∑ i, S.centerMean L a c e v i) - density c * ∑ i, (L.norm i)⁻¹| ≤ 40*(d:ℝ)^2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun i => 20*(d:ℝ)^2*((L.norm i)⁻¹)^2) (fun i _ => ?_)).trans ?_)
    · simpa [div_eq_mul_inv] using S.center_main L a c e v i
    · simp_rw [← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (L.squares univ) (sq_nonneg (d:ℝ))]
  have h2 := L.reciprocal hY ht hall
  obtain ⟨hl,hu⟩ := density_range c
  have h3 : |density c * (∑ i, (L.norm i)⁻¹) - density c * log Y| ≤ F₀ + 12 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (by linarith : 0 ≤ density c)]
    simpa using mul_le_mul hu h2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h3).trans_eq (by ring))

end ProductBr.Study
