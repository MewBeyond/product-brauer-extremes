import ProductBr.LowDegree

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F) (A : S.E → S.sample → Prop)
  (v : S.V) (y : S.Ω v)

def degree := ((S.graph.star v).card:ℝ)
def leaves (x : S.sample) := S.tallyOn A (S.graph.star v) (Function.update x v y)
def weak (L : ℝ) := ∑ e ∈ S.graph.star v, bit (S.pinnedPr A e v y < L)

lemma star_mean : S.P.E (S.leaves A v y) =
    ∑ e ∈ S.graph.star v, S.pinnedPr A e v y :=
  S.P.sum _ (fun e x => bit (A e (Function.update x v y)))

lemma leaf_bound (L : ℝ) :
    (S.degree v-S.weak A v y L)*L ≤ S.P.E (S.leaves A v y) := by
  rw [sub_mul,weak,sum_mul,degree,S.star_mean]
  have he : ((S.graph.star v).card : ℝ)*L = ∑ _e ∈ S.graph.star v, L := by simp
  rw [he,← sum_sub_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases hi : S.pinnedPr A e v y < L
  · rw [bit_yes hi,one_mul,sub_self]
    exact S.P.pr_nn _
  rw [bit_no hi,zero_mul,sub_zero]
  exact not_lt.mp hi

lemma star_variance (ha : ∀ e, Reads (S.graph.ends e) (fun x => bit (A e x))) :
    S.P.variance (S.leaves A v y) ≤ S.P.E (S.leaves A v y) := by
  rw [S.star_mean]
  let f := fun e (x : S.sample) => bit (A e (Function.update x v y))
  have ht : ∀ e, Reads ((S.graph.ends e).erase v) (f e) :=
    fun e => S.graph.leaves_read (ha e) y
  have hs := S.P.var_additive (S.graph.star v) f (fun e he g hg ne =>
    Law.separate S.U (ht e) (ht g) (S.graph.distinct_leaves
      ((S.graph.at_star e v).mp he) ((S.graph.at_star g v).mp hg) ne))
  exact hs.le.trans (sum_le_sum fun e _ => S.P.var_bit _)

end ProductBr.Study
