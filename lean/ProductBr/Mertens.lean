import ProductBr.MertensProduct

noncomputable section
open Finset Real
namespace ProductBr

namespace Mertens

lemma log_lower {x : ℝ} (hx : 0 ≤ x) : x - x^2 ≤ log (1+x) := by
  have hp : 0 < 1 + x := by positivity
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hl
  have h : (1+x)⁻¹ ≤ 1-x+x^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [show 0 ≤ x^3 by positivity]
  linarith

lemma reciprocal_upper (s : Finset ℕ) {Y : ℝ} (hy : 1 ≤ Y)
    (h : ∀ p ∈ s, Nat.Prime p ∧ log p ≤ Y) :
    (∑ p ∈ s, (p:ℝ)⁻¹) ≤ log Y + 12 := by
  have hy0 : 0 < Y := by linarith
  have hu := log_le_log (product_pos _) (product_bound s hy h)
  rw [log_mul (by norm_num) hy0.ne',product,log_prod _ _ (fun _ _ => by positivity)] at hu
  have hr := sum_le_sum (s := s) (fun p _ => log_lower (by positivity : 0 ≤ (p:ℝ)⁻¹))
  rw [sum_sub_distrib] at hr
  linarith [recip_squares s (fun p hp => (h p hp).1.pos),
    log_le_sub_one_of_pos (by norm_num : 0 < (10:ℝ))]

lemma reciprocal_lower {Y : ℝ} (hy : 0 < Y) :
    log Y - 1 ≤ ∑ p ∈ (⌊exp Y⌋₊+1).primesBelow, (p:ℝ)⁻¹ := by
  let n := ⌊exp Y⌋₊
  let s := (n+1).primesBelow
  have he : exp Y < (↑(n+1):ℝ) := by simpa [n] using Nat.lt_floor_add_one (exp Y)
  have hl := ((lt_log_iff_exp_lt ((exp_pos Y).trans he)).mpr he).le.trans
    ((log_add_one_le_harmonic n).trans (harmonic_lower n))
  have ht := log_le_log hy hl
  rw [log_mul (by norm_num) (product_pos _).ne',product,
    log_prod _ _ (fun _ _ => by positivity)] at ht
  have hr : (∑ p ∈ s, log (1+(p:ℝ)⁻¹)) ≤ ∑ p ∈ s, (p:ℝ)⁻¹ := by
    refine sum_le_sum fun p _ => ?_
    linarith [log_le_sub_one_of_pos (show 0 < 1+(p:ℝ)⁻¹ by positivity)]
  change log Y ≤ log 2 + ∑ p ∈ s, log (1+(p:ℝ)⁻¹) at ht
  change log Y - 1 ≤ ∑ p ∈ s, (p:ℝ)⁻¹
  linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

end Mertens

namespace PrimeList
variable {ι : Type} [Fintype ι] (P : PrimeList ι)

/-- No prime above the fixed exceptional range is skipped. -/
def Covers (F : ℕ) (Y : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → F < p → log p ≤ Y → ∃ i, P.p i = p

lemma reciprocal {Y : ℝ} {F : ℕ} (hY : 1 ≤ Y)
    (ht : ∀ i, P.cost i ≤ Y) (hall : P.Covers F Y) :
    |(∑ i, (P.norm i)⁻¹) - log Y| ≤ F + 12 := by
  let s := univ.image P.p
  let t := (⌊exp Y⌋₊ + 1).primesBelow
  have hs : ∀ p ∈ s, Nat.Prime p ∧ log p ≤ Y := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨P.prime i,ht i⟩
  have ht' : ∀ p ∈ t, Nat.Prime p ∧ log p ≤ Y := by
    intro p hp
    obtain ⟨hl,pr⟩ := Nat.mem_primesBelow.mp hp
    exact ⟨pr,(log_le_iff_le_exp (by exact_mod_cast pr.pos : (0:ℝ) < p)).mpr
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ hl)).trans (Nat.floor_le (exp_pos Y).le))⟩
  have hst : s ⊆ t := by
    intro p hp
    obtain ⟨pr,hu⟩ := hs p hp
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_floor
      ((log_le_iff_le_exp (by exact_mod_cast pr.pos : (0:ℝ) < p)).mp hu)),pr⟩
  have hm : t \ s ⊆ Icc 1 F := by
    intro p hp
    obtain ⟨hts,hns⟩ := mem_sdiff.mp hp
    obtain ⟨pr,le⟩ := ht' p hts
    refine mem_Icc.mpr ⟨pr.pos,le_of_not_gt ?_⟩
    intro hpF
    obtain ⟨i,rfl⟩ := hall p pr hpF le
    exact hns (mem_image_of_mem _ (mem_univ i))
  have hd : (∑ p ∈ t \ s, (p:ℝ)⁻¹) ≤ F := by
    have he := card_le_card hm
    rw [Nat.card_Icc,Nat.add_sub_cancel] at he
    have h1 : ∀ p ∈ t \ s, (p:ℝ)⁻¹ ≤ 1 := by
      intro p hp
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (mem_Icc.mp (hm hp)).1)
    refine (sum_le_sum h1).trans ?_
    simpa using (show ((t \ s).card:ℝ) ≤ F by exact_mod_cast he)
  have e : (∑ i, (P.norm i)⁻¹) = ∑ p ∈ s, (p:ℝ)⁻¹ :=
    by unfold s; rw [sum_image P.inj.injOn]; rfl
  rw [e,abs_le]
  have hl : log Y - 1 ≤ ∑ p ∈ t, (p:ℝ)⁻¹ := Mertens.reciprocal_lower (by linarith)
  rw [← sum_sdiff hst] at hl
  constructor <;> linarith [Mertens.reciprocal_upper s hY hs,Nat.cast_nonneg (α := ℝ) F]

end PrimeList

end ProductBr
