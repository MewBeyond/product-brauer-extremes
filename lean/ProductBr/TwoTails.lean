import ProductBr.BinLaw

noncomputable section
open Real Finset Filter Topology ProductBr.Extreme
namespace ProductBr

namespace Study

variable {d F : ℕ} (S : Study d F)

def rays (c : Label) (z : Bool → ℝ) := fun b => Bin.ray c b (z b)

def band (c : Label) (m : ℝ) (t : Bool → ℝ → ℝ) (z : Bool → ℝ) (x : S.sample) :=
  ∀ e, m - √m * t false (z false) ≤ S.W c e x ∧ S.W c e x ≤ m + √m * t true (z true)

lemma empty_rays (c : Label) (rho : ℝ) (t : Bool → ℝ → ℝ) (z : Bool → ℝ) (x : S.sample) :
    S.counts rho t (rays c z) x = (fun _ => 0) ↔ S.band c (rho*S.T) t z x := by
  simp only [funext_iff,counts,card_eq_zero,filter_eq_empty_iff,mem_univ,forall_const,
    inBin,rays,Bin.ray_contains,Bool.forall_bool,band,crosses,not_lt]
  simp only [Bin.ray,sign,if_false,if_true,Bool.false_eq_true,one_mul,neg_mul]
  constructor
  · rintro ⟨h1,h2⟩ e
    constructor <;> linarith [@h1 e,@h2 e]
  intro h
  constructor <;> intro e <;> linarith [(h e).1,(h e).2]

end Study

namespace Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {rho : ℝ} {t : α → Bool → ℝ → ℝ} {a : Bool → ℝ}
  (U : Calibration l (fun i => (S i).M) (fun i => (S i).T) rho t a)
  {κ : Type} [Fintype κ] [DecidableEq κ]
include H U

theorem two_counts (c : Label) (hc : density c = rho) (z : Bool → ℝ) (k : Bool → ℕ) :
    Tendsto (fun i => (S i).P.pr (fun x => (S i).counts rho (t i) (Study.rays c z) x = k)) l
      (𝓝 (Poi.mass (a true * exp (-z true)) (k true) *
        Poi.mass (a false * exp (-z false)) (k false))) := by
  have hs : Separated (Study.rays c z) := fun _ _ _ he => Or.inl he
  simpa only [Study.rays,Bin.ray_intensity,Fintype.prod_bool] using
    H.poisson_bins U (Study.rays c z) (fun _ => hc) hs k

theorem gumbel (c : Label) (hc : density c = rho) (z : Bool → ℝ) :
    Tendsto (fun i => (S i).P.pr ((S i).band c (rho*(S i).T) (t i) z)) l
      (𝓝 (exp (-(a true * exp (-z true)) - a false * exp (-z false)))) := by
  have h := H.two_counts U c hc z (fun _ => 0)
  rw [Poi.zero,Poi.zero,← exp_add,← sub_eq_add_neg] at h
  exact h.congr fun i => (S i).P.pr_cong ((S i).empty_rays c rho (t i) z)

end Regime

end ProductBr
