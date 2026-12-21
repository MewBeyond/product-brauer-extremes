import ProductBr.Geometry

noncomputable section
open Finset Real
namespace ProductBr.Study

open scoped Classical

variable {d F : ℕ} (S : Study d F)
variable {ι : Type} (L : PrimeList ι) (a : ∀ i, goodPrime (L.p i) S.Q)
variable {κ : Type} [Fintype κ] {rho : ℝ} (B : Columns κ S.E rho)

def letter (i : ι) (x : S.board L a i) : Finset κ :=
  S.graph.mask (fun _ => id) B (S.Q : (S.site _ (a i)).K) x

theorem letter_actual (i : ι) (x : S.sample) (j : κ) :
    j ∈ S.letter L a B i (S.actual L a i x) ↔
      S.localHit (L.p i) (a i) (B.kind j) (B.edge j) x := Pairing.mem_mask _ _ _ _ _ _

theorem letter_pattern (hr : 1/2 ≤ rho ∧ rho ≤ 1) (i : ι) :
    Pattern (S.model L a (S.letter L a B) i) (L.norm i) (rho/L.norm i) (20*(d:ℝ)^2) := by
  let Z := S.site _ (a i)
  exact S.graph.mask_pattern Z.ideal B (Z.regular (a i) S.hd S.bounded) hr
    (by unfold PrimeList.norm; exact_mod_cast (show 3 ≤ L.p i from le_trans (by decide) (a i).2.1))
    (by unfold PrimeList.norm; exact_mod_cast Z.size) (Z.multiplier (a i))

theorem letter_rate (i : ι) :
    Block.rate ∅ (S.model L a (S.letter L a B)) i ≤
      4*Fintype.card κ*d/L.norm i := by
  let Z := S.site _ (a i)
  exact S.graph.mask_rate Z.ideal B (Z.regular (a i) S.hd S.bounded)
    (by exact_mod_cast S.hd) (L.pos i) S.Q

def touched : Finset S.V := univ.biUnion fun j => S.graph.ends (B.edge j)

lemma touched_size : (S.touched B).card ≤ 2 * Fintype.card κ := by
  refine (card_biUnion_le).trans ?_
  simp [mul_comm]

theorem letter_levels [Fintype ι] [DecidableEq ι] {h : ℕ} {C : ℝ}
    (geo : S.Level h C) (hk : 2 * Fintype.card κ ≤ h) :
    Levels (S.data L a (S.letter L a B)) (Law.family (S.model L a (S.letter L a B)))
      (fun i => C*L.cost i) (S.remainder C) := by
  refine S.transfer L a geo _ ((S.touched_size B).trans hk) _ ?_
  intro i x y he
  ext j
  have hxy : ∀ v ∈ S.graph.ends (B.edge j), x v = y v := fun v hv =>
    he v (mem_biUnion.mpr ⟨j,mem_univ _,hv⟩)
  simp only [letter,Pairing.mem_mask,Pairing.event,hxy _ (by simp : S.graph.l (B.edge j) ∈ _),
    hxy _ (by simp : S.graph.r (B.edge j) ∈ _)]

end ProductBr.Study
