import ProductBr.Bins

noncomputable section
open Real Finset Filter Topology ProductBr.Moderate ProductBr.Normal
namespace ProductBr.Extreme

lemma crosses_mono {m x y z : ℝ} {b : Bool} (h : y ≤ z) (hx : crosses m x b z) :
    crosses m x b y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)) hx

lemma common_side {m x y z : ℝ} {b c : Bool} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : crosses m x b y) (h2 : crosses m x c z) : b = c := by
  have h3 := (mul_nonneg hy (sqrt_nonneg m)).trans_lt h1
  have h4 := (mul_nonneg hz (sqrt_nonneg m)).trans_lt h2
  cases b <;> cases c <;> simp [sign] at * <;> linarith

variable {α : Type} {l : Filter α} {M T : α → ℝ} {rho : ℝ}
  {t : α → Bool → ℝ → ℝ} {a : Bool → ℝ} (H : Calibration l M T rho t a)
include H

lemma Calibration.weak (b : Bool) {y z : ℝ} (h : y ≤ z) :
    ∀ᶠ i in l, t i b y ≤ t i b z := by
  rcases h.eq_or_lt with e|e
  · subst z; exact .of_forall fun _ => le_rfl
  exact (H.mono b e).mono fun _ h => h.le

lemma Calibration.split (A : Bin) :
    ∀ᶠ i in l, ∀ x m, bit (A.contains m (t i) x) =
      ∑ b, A.coef b * bit (crosses m x A.side (t i A.side (A.point b))) := by
  cases h : A.hi with
  | none => exact .of_forall fun i x m => by simp [Bin.contains,Bin.coef,Bin.point,h]
  | some y =>
    filter_upwards [H.mono A.side (A.proper y h)] with i hi x m
    simp [Bin.contains,Bin.coef,Bin.point,h]
    by_cases hh : crosses m x A.side (t i A.side y)
    · simp [hh,crosses_mono hi.le hh]
    simp [hh]

lemma Calibration.apart {A B : Bin} (hs : A.side=B.side) (hb : A.before B) :
    ∀ᶠ i in l, ∀ x m, A.contains m (t i) x → B.contains m (t i) x → False := by
  obtain ⟨y,hy,hl⟩ := hb
  filter_upwards [H.weak B.side hl] with i hi x m h1 h2
  apply h1.2 y hy
  rw [hs]
  exact crosses_mono hi h2.1

lemma Calibration.disjoint {κ : Type} {B : κ → Bin} (h : Separated B)
    (j k : κ) : ∀ᶠ i in l, ∀ x m, (B j).kind = (B k).kind →
      (B j).contains m (t i) x → (B k).contains m (t i) x → j=k := by
  by_cases he : (B j).kind = (B k).kind
  · by_cases hs : (B j).side = (B k).side
    · rcases h j k he hs with h1|h1|h1
      · exact .of_forall fun _ _ _ _ _ _ => h1
      · exact (H.apart hs h1).mono fun _ hi x m _ h2 h3 => (hi x m h2 h3).elim
      exact (H.apart hs.symm h1).mono fun _ hi x m _ h2 h3 => (hi x m h3 h2).elim
    filter_upwards [(H.big (B j).side (B j).lo).eventually_ge_atTop 0,
      (H.big (B k).side (B k).lo).eventually_ge_atTop 0] with i h1 h2 x m _ h3 h4
    exact (hs (common_side h1 h2 h3.1 h4.1)).elim
  exact .of_forall fun _ _ _ hk => (he hk).elim

end ProductBr.Extreme
