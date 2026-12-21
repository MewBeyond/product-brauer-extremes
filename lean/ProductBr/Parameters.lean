import ProductBr.Family

noncomputable section
open Filter Finset Polynomial
namespace ProductBr.Family

variable (G : Family) (i : ℕ)

theorem good_iff (r : ℕ) :
    goodPrime r (G.Q i) ↔ Nat.Prime r ∧ 7 ≤ r ∧ ¬ r ∣ G.q := by
  have hn : G.n i ≠ 0 := by unfold n; omega
  exact ⟨fun h => ⟨h.1,h.2.1,fun he => h.2.2 (he.trans (dvd_pow_self _ hn))⟩,
    fun h => ⟨h.1,h.2.1,fun he => h.2.2 (h.1.dvd_of_dvd_pow he)⟩⟩

lemma bad_char : ¬ goodPrime G.p (G.Q i) := by
  obtain ⟨m,h,hq⟩ := G.prime_power.2
  rw [good_iff,hq]
  exact fun he => he.2.2 (dvd_pow_self _ h.ne')

structure Extension where
  K : Type
  [fieldK : Field K]
  [finiteK : Fintype K]
  emb : G.k →+* K
  size : Fintype.card K = G.Q i

attribute [instance] Extension.fieldK Extension.finiteK

namespace Extension

variable {G i} (X : G.Extension i)

def branch (j : G.J) : X.K[X] := (G.f j).map X.emb

def Param (j : G.J) := { t : X.K // (X.branch j).eval t ≠ 0 }

instance finiteParam (j : G.J) : Fintype (X.Param j) := by
  classical
  unfold Param
  exact inferInstance

instance available (j : G.J) : Nonempty (X.Param j) := by
  have h : (X.branch j).natDegree < Fintype.card X.K := by
    rw [branch,(G.monic j).natDegree_map,G.size,X.size]
    exact (G.bound _).trans_lt (G.enough _)
  have he := ((G.monic j).map X.emb).ne_zero
  obtain ⟨t,ht⟩ := exists_eval_ne_zero_of_natDegree_lt_card (X.branch j) he
    (by rw [Cardinal.mk_fintype]; exact_mod_cast h)
  exact ⟨t,ht⟩

def curve (j : G.J) (t : X.Param j) := (C t.val - Polynomial.X) * X.branch j

end Extension

end ProductBr.Family
