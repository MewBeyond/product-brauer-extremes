import ProductBr.RateRules
import ProductBr.Sandwich

noncomputable section
open Real Finset Filter Topology
namespace ProductBr

namespace Time

def scale (Q : ℕ) : ℝ := log (log Q)

lemma positive_log {Q : ℕ} (h : 2 ≤ Q) : 0 < log (Q:ℝ) :=
  log_pos (by exact_mod_cast (show 1 < Q from h))

lemma restore {Q : ℕ} (h : 2 ≤ Q) : exp (scale Q) = log Q :=
  exp_log (positive_log h)

variable {α : Type} {l : Filter α} {Q : α → ℕ}

theorem grows (h : Tendsto Q l atTop) :
    Tendsto (fun i => scale (Q i)) l atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h))

theorem log_rate (h : Tendsto Q l atTop) :
    Rate l (fun i => scale (Q i)) (fun i => log (Q i)) 1 :=
  Rate.power (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h))

end Time

namespace Study

variable {d F : ℕ} (S : Study d F)
variable {C : ℝ} {u h : ℕ}

lemma Level.weaken {C D : ℝ} {h k : ℕ} (geo : S.Level h C)
    (hk : k ≤ h) (hc : 0 ≤ C) (hD : C ≤ D) : S.Level k D := by
  intro J _ _ L a s t ht f hf hb
  exact (geo L a s t (ht.trans hk) f hf hb).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hD (exp_pos _).le)
    (exp_le_exp.mpr (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right hD (L.cost_pos i).le))
    (exp_pos _).le (S.remainder_nn (hc.trans hD)))

end Study

/-- A directed collection of finite experiments, with uniform geometric
constants at each fixed number of vertices. -/
structure Regime {α : Type} (l : Filter α) {d F : ℕ} (S : α → Study d F) : Prop where
  grow : Tendsto (fun i => (S i).Q) l atTop
  level (h : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, (S i).Level h C

namespace Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F}
  (H : Regime l S)
include H

theorem budget (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ 4*d ≤ C ∧ 4*k*d ≤ C ∧
    ∀ᶠ i in l, (S i).Level (2*k+2) C := by
  obtain ⟨C,hc,he⟩ := H.level (2*k+2)
  let x := max (max C 1) (max (4*(d:ℝ)) (4*k*d))
  have h1 : C ≤ x := (le_max_left _ _).trans (le_max_left _ _)
  exact ⟨x,(le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _),
    he.mono fun i hi => Study.Level.weaken (S i) hi le_rfl hc h1⟩

theorem index : Tendsto (fun i => Time.scale (S i).Q) l atTop := Time.grows H.grow

theorem pull {β : Type} {m : Filter β} {u : β → α} (hu : Tendsto u m l) :
    Regime m (fun i => S (u i)) :=
  ⟨H.grow.comp hu,fun k => by
    obtain ⟨C,hc,h⟩ := H.level k
    exact ⟨C,hc,hu.eventually h⟩⟩

end Regime

end ProductBr
