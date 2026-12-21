import ProductBr.BinTests
import ProductBr.Allocations

noncomputable section
open Real Finset Filter Topology ProductBr.Extreme
namespace ProductBr

def Study.T {d F : ℕ} (S : Study d F) : ℝ := Time.scale S.Q
def Study.M {d F : ℕ} (S : Study d F) : ℝ := (Fintype.card S.E : ℝ)

theorem Extreme.Calibration.pull {α : Type} {l : Filter α} {M T : α → ℝ} {rho : ℝ}
  {t : α → Bool → ℝ → ℝ} {a : Bool → ℝ} (H : Calibration l M T rho t a)
    {γ : Type} {m : Filter γ} {u : γ → α} (hu : Tendsto u m l) :
    Calibration m (fun i => M (u i)) (fun i => T (u i)) rho (fun i => t (u i)) a :=
  ⟨H.size.comp hu,H.density,H.pos,fun b z => (H.big b z).comp hu,
    fun b z => (H.small b z).comp hu,fun b _ _ h => hu.eventually (H.mono b h),
    fun b z => (H.limit b z).comp hu⟩

namespace Regime

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F} (H : Regime l S)
variable {rho : ℝ} {t : α → Bool → ℝ → ℝ} {a : Bool → ℝ}
  (U : Calibration l (fun i => (S i).M) (fun i => (S i).T) rho t a)
  {κ : Type} [Fintype κ] [DecidableEq κ]
include H U

theorem rare_columns (B : ∀ i, Columns κ (S i).E rho) (b : κ → Bool) (z : κ → ℝ) :
    Tendsto (fun i => (S i).M^Fintype.card κ * (S i).P.pr (fun x => ∀ j,
      crosses (rho*(S i).T) ((S i).values (B i) x j) (b j) (t i (b j) (z j)))) l
      (𝓝 (∏ j, a (b j) * exp (-z j))) := by
  have h1 := H.joint_tails B U.density (fun _ => b) (fun i j => t i (b j) (z j))
    (fun j => (U.big (b j) (z j)).eventually_ge_atTop 0)
    (fun j => U.small (b j) (z j))
  have h2 := tendsto_finset_prod univ (fun j _ => U.limit (b j) (z j))
  have he := h2.mul h1
  rw [mul_one] at he
  refine he.congr fun i => ?_
  simp only [Study.T]
  rw [prod_mul_distrib,prod_const,card_univ,mul_assoc,mul_div_cancel₀ _ ?_]
  · rfl
  exact (prod_pos fun _ _ => Normal.main_pos _ _ _).ne'

end Regime

end ProductBr
