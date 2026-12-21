import ProductBr.Parameters
import Mathlib.FieldTheory.Perfect

noncomputable section
open Polynomial
namespace ProductBr.Family.Extension

variable {G : Family} {i : ℕ} (X : G.Extension i)

theorem odd_degree (j : G.J) (t : X.Param j) : (X.curve j t).natDegree = 2 * G.g j + 1 := by
  unfold curve branch
  rw [← neg_sub,neg_mul,natDegree_neg,
    natDegree_mul (X_sub_C_ne_zero _) ((G.monic j).map X.emb).ne_zero,natDegree_X_sub_C,
    (G.monic j).natDegree_map,G.size,add_comm]

theorem squarefree (j : G.J) (t : X.Param j) : Squarefree (X.curve j t) := by
  have hf : (X.branch j).Separable :=
    (PerfectField.separable_iff_squarefree.mpr (G.squarefree j)).map
  have hc : IsCoprime (Polynomial.X-C t.val) (X.branch j) := by
    rw [(irreducible_X_sub_C t.val).coprime_iff_not_dvd,dvd_iff_isRoot,IsRoot.def]
    exact t.property
  have h := (separable_X_sub_C.mul hf hc).squarefree
  rw [curve,← neg_sub,neg_mul]
  exact fun x hx => h x (dvd_neg.mp hx)

end ProductBr.Family.Extension
