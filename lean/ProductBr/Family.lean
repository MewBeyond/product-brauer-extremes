import ProductBr.Site
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section
open Filter Finset Polynomial
namespace ProductBr

/-- The fixed ground field and the given finite list, with repetitions allowed. -/
structure Family where
  k : Type
  [ground : Field k]
  [finite : Fintype k]
  p : ℕ
  [characteristic : CharP k p]
  odd : 2 < p
  J : Type
  [list : Fintype J]
  [indices : Nonempty J]
  g : J → ℕ
  positive : ∀ j, 1 ≤ g j
  f : J → k[X]
  monic : ∀ j, (f j).Monic
  squarefree : ∀ j, Squarefree (f j)
  size : ∀ j, (f j).natDegree = 2 * g j

attribute [instance] Family.ground Family.finite Family.characteristic Family.list Family.indices

namespace Family

variable (G : Family)

def q := Fintype.card G.k
def d := 1 + ∑ j, 2 * G.g j
def bad := G.q + 6

/-- A cofinal reindexing removes small fields with too few parameters. -/
def n (i : ℕ) := G.d + 1 + i
def Q (i : ℕ) := G.q ^ G.n i

lemma prime_power : Nat.Prime G.p ∧ ∃ m : ℕ, 0 < m ∧ G.q = G.p ^ m := by
  obtain ⟨m,hp,hm⟩ := FiniteField.card G.k G.p
  exact ⟨hp,_,m.pos,hm⟩

lemma q_lower : 2 ≤ G.q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance

lemma bound (j : G.J) : 2 * G.g j ≤ G.d :=
  (single_le_sum (f:=fun i => 2 * G.g i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (Nat.le_add_left _ _)

lemma enough (i : ℕ) : G.d < G.Q i :=
  (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left G.q_lower (G.n i))).trans'
    (by unfold n; omega)

lemma grow : Tendsto G.Q atTop atTop :=
  tendsto_atTop_mono (fun i => le_trans (by unfold n; omega : i ≤ G.n i)
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left G.q_lower _))) tendsto_id

lemma good (i r : ℕ) (hr : Nat.Prime r) (h : G.bad < r) : goodPrime r (G.Q i) := by
  unfold bad at h
  refine ⟨hr,by omega,?_⟩
  intro hk
  exact (Nat.le_of_dvd (by have := G.q_lower; omega : 0 < G.q)
    (hr.dvd_of_dvd_pow hk)).not_gt (by omega)

end Family

end ProductBr
