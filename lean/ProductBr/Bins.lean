import ProductBr.Calibrated
import ProductBr.Differences

noncomputable section
open Real Finset Filter Topology ProductBr.Moderate ProductBr.Normal
namespace ProductBr.Extreme

def crosses (m : ℝ) (x : ℝ) (b : Bool) (u : ℝ) := u * √m < sign b * (x-m)

structure Bin where
  kind : Label
  side : Bool
  lo : ℝ
  hi : Option ℝ
  proper : ∀ y, hi = some y → lo < y

namespace Bin

def ray (c : Label) (b : Bool) (x : ℝ) : Bin := ⟨c,b,x,none,by simp⟩
def point (A : Bin) (b : Bool) := if b then A.lo else A.hi.getD A.lo
def coef (A : Bin) (b : Bool) : ℝ := if b then 1 else if A.hi.isSome then -1 else 0
def intensity (A : Bin) (a : Bool → ℝ) :=
  ∑ b, A.coef b * (a A.side * exp (-A.point b))
def contains (A : Bin) (m : ℝ) (u : Bool → ℝ → ℝ) (x : ℝ) :=
  crosses m x A.side (u A.side A.lo) ∧
    ∀ y, A.hi = some y → ¬crosses m x A.side (u A.side y)
def before (A B : Bin) := ∃ y, A.hi = some y ∧ y ≤ B.lo

@[simp] lemma ray_intensity (a : Bool → ℝ) (c : Label) (b : Bool) (x : ℝ) :
    (ray c b x).intensity a = a b * exp (-x) := by
  simp [intensity,ray,point,coef]

lemma interval_intensity (a : Bool → ℝ) {A : Bin} {y : ℝ} (hy : A.hi = some y) :
    A.intensity a = a A.side * (exp (-A.lo) - exp (-y)) := by
  simp [intensity,point,coef,hy]
  ring

lemma positive (a : Bool → ℝ) (ha : ∀ b, 0 < a b) (A : Bin) : 0 < A.intensity a := by
  cases h : A.hi with
  | none =>
    simpa [intensity,point,coef,h] using mul_pos (ha A.side) (exp_pos (-A.lo))
  | some y =>
    rw [interval_intensity a h]
    exact mul_pos (ha _) (sub_pos.mpr (exp_lt_exp.mpr (neg_lt_neg (A.proper y h))))

@[simp] lemma ray_contains (c : Label) (b : Bool) (z m : ℝ) (u : Bool → ℝ → ℝ) (x : ℝ) :
    (ray c b z).contains m u x ↔ crosses m x b (u b z) := by simp [ray,contains]

end Bin

def Separated {κ : Type} (B : κ → Bin) :=
  ∀ i j, (B i).kind = (B j).kind → (B i).side = (B j).side →
    i=j ∨ (B i).before (B j) ∨ (B j).before (B i)

end ProductBr.Extreme
