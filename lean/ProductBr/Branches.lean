import ProductBr.EntropyRoots

noncomputable section
open Real Filter Topology
namespace ProductBr

def highRoot (s : ℝ) := if h : 0 < s then (upper_root h).choose else 1
def lowRoot (s : ℝ) :=
  if h : 0 < s ∧ s < 1 then (lower_root h.1 h.2).choose else 0

variable {s x : ℝ}

lemma high_spec (h : 0 < s) : 1 < highRoot s ∧ rate (highRoot s) = s := by
  rw [highRoot,dif_pos h]; exact (upper_root h).choose_spec

lemma low_spec (h : 0 < s) (h1 : s < 1) :
    0 < lowRoot s ∧ lowRoot s < 1 ∧ rate (lowRoot s) = s := by
  rw [lowRoot,dif_pos (And.intro h h1)]; exact (lower_root h h1).choose_spec

lemma low_zero (h : 1 ≤ s) : lowRoot s = 0 := by
  rw [lowRoot,dif_neg (fun e => not_lt.mpr h e.2)]

lemma high_unique (h : 0 < s) (hx : 1 < x) (he : rate x = s) : x = highRoot s := by
  obtain ⟨h1,h2⟩ := high_spec h
  rcases lt_trichotomy x (highRoot s) with h|h|h
  · linarith [rising hx.le h]
  · exact h
  linarith [rising h1.le h]

lemma low_unique (h : 0 < s) (h1 : s < 1) (hx : 0 < x) (hu : x < 1)
    (he : rate x = s) : x = lowRoot s := by
  obtain ⟨hl,hz,h2⟩ := low_spec h h1
  rcases lt_trichotomy x (lowRoot s) with h|h|h
  · linarith [falling hx.le h hz.le]
  · exact h
  linarith [falling hl.le h hu.le]

lemma low_bounds (h : 0 < s) :
    0 ≤ lowRoot s ∧ lowRoot s < 1 ∧ rate (lowRoot s) ≤ s := by
  rcases lt_or_ge s 1 with ht|ht
  · obtain ⟨h0,h1,he⟩ := low_spec h ht
    exact ⟨h0.le,h1,he.le⟩
  rw [low_zero ht,rate_zero]
  exact ⟨le_rfl,zero_lt_one,ht⟩

theorem below_low (h : 0 < s) (hx : 0 ≤ x) (hl : x < lowRoot s) : s < rate x := by
  have h1 : s < 1 := lt_of_not_ge fun e => (low_zero e).symm.not_lt (hx.trans_lt hl)
  have hs := low_spec h h1
  exact hs.2.2.symm.trans_lt (falling hx hl hs.2.1.le)

theorem above_low (h : 0 < s) (hx : lowRoot s < x) (hu : x ≤ 1) : rate x < s :=
  (falling (low_bounds h).1 hx hu).trans_le (low_bounds h).2.2

end ProductBr
