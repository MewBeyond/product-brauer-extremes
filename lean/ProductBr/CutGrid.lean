import ProductBr.Process

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Extreme

/-- A finite set of requested exceedance levels, with a mark and direction. -/
@[ext] structure Cut where
  kind : Label
  side : Bool
  z : ℝ
  deriving DecidableEq

namespace Cut

variable {D : Finset Cut}

def ray (i : D) : Bin := Bin.ray i.val.kind i.val.side i.val.z

def above (i : D) : Finset D :=
  univ.filter fun j => i.val.kind = j.val.kind ∧ i.val.side = j.val.side ∧ i.val.z < j.val.z

def heights (i : D) : Finset ℝ := (above i).image fun j => j.val.z

def top (i : D) : Option ℝ :=
  if h : (heights i).Nonempty then some ((heights i).min' h) else none

lemma member {i : D} {z : ℝ} (h : top i = some z) :
    ∃ j : D, i.val.kind = j.val.kind ∧ i.val.side = j.val.side ∧ i.val.z < j.val.z ∧ j.val.z = z := by
  rw [top] at h
  split_ifs at h with he
  · have hm := min'_mem (heights i) he
    rw [Option.some.inj h] at hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    obtain ⟨-,hk,hs,hz⟩ := mem_filter.mp hj
    exact ⟨j,hk,hs,hz,rfl⟩

def cell (i : D) : Bin :=
  ⟨i.val.kind,i.val.side,i.val.z,top i,by
    intro z h
    obtain ⟨j,_,_,hz,rfl⟩ := member h
    exact hz⟩

lemma next_le {i j : D} (hk : i.val.kind = j.val.kind) (hs : i.val.side = j.val.side)
    (hz : i.val.z < j.val.z) : (cell i).before (cell j) := by
  have h : j.val.z ∈ heights i :=
    mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hk,hs,hz⟩,rfl⟩
  exact ⟨_,dif_pos (show (heights i).Nonempty from ⟨_,h⟩),min'_le _ _ h⟩

theorem disjoint (D : Finset Cut) : Separated (cell (D:=D)) := by
  intro i j hk hs
  rcases lt_trichotomy i.val.z j.val.z with hz|hz|hz
  · exact Or.inr (Or.inl (next_le hk hs hz))
  · exact Or.inl (Subtype.ext (Cut.ext hk hs hz))
  exact Or.inr (Or.inr (next_le hk.symm hs.symm hz))

def suffix (i : D) : Finset D :=
  univ.filter fun j => i.val.kind = j.val.kind ∧ i.val.side = j.val.side ∧ i.val.z ≤ j.val.z

def accumulate (k : D → ℕ) (i : D) := ∑ j ∈ suffix i, k j

end Cut

end ProductBr.Extreme
