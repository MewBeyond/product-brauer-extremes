import ProductBr.Subsets
import ProductBr.Coordinates

noncomputable section
open Finset Real
namespace ProductBr.Block

open scoped Classical

variable {ι A : Type} (o : A)
  (s : Finset ι) (k : ℕ)

def size (x : ι → A) : ℕ := (s.filter fun i => x i ≠ o).card

def emptyTest (x : ι → A) := bit (size o s x = 0)

def U (x : ι → A) := alternating (2*k) (size o s x)

def L (x : ι → A) := alternating (2*k-1) (size o s x)

def gap (x : ι → A) := ((size o s x).choose (2*k) : ℝ)

lemma size_reads {x y : ι → A} (h : ∀ i ∈ s, x i = y i) :
    size o s x = size o s y := by
  unfold size
  exact congrArg Finset.card (filter_congr (fun i hi => by rw [h i hi]))

lemma U_reads : Reads s (U o s k) := by
  intro x y h; unfold U; rw [size_reads o s h]

lemma gap_reads : Reads s (gap o s k) := by
  intro x y h; unfold gap; rw [size_reads o s h]

lemma empty_reads : Reads s (emptyTest o s) := by
  intro x y h; unfold emptyTest; rw [size_reads o s h]

lemma empty_upper (x : ι → A) : emptyTest o s x ≤ U o s k x := bon_even _ _

lemma sandwich (hk : 0 < k) (x : ι → A) :
    U o s k x - emptyTest o s x ≤ gap o s k x := bon_loss _ _ hk

lemma gap_eq (hk : 0 < k) (x : ι → A) :
    gap o s k x = U o s k x - L o s k x := (bon_gap _ _ hk).symm

lemma empty_eq (x : ι → A) :
    emptyTest o s x = bit (∀ i ∈ s, x i = o) := by
  simp [emptyTest,size]

variable [Fintype A]

def rate (D : ι → Law A) (i : ι) := (D i).pr fun a => a ≠ o

variable (D : ι → Law A)

lemma rate_nn (i : ι) : 0 ≤ rate o D i := (D i).pr_nn _

variable [Fintype ι] [DecidableEq ι]

lemma no_hit : (Law.family D).E (emptyTest o s) = ∏ i ∈ s, (1 - rate o D i) := by
  have h : emptyTest o s = (fun x : ι → A => ∏ i ∈ s, bit (x i = o)) := by
    funext x; rw [empty_eq,bit_prod]
  rw [h, Law.family_sub D s (fun _ x => bit (x = o))]
  refine prod_congr rfl ?_
  intro i _
  change (D i).pr (fun a => a = o) = 1 - (D i).pr (fun a => ¬a = o)
  rw [Law.pr_not,sub_sub_cancel]

lemma gap_mean :
    (Law.family D).E (gap o s k) = symmetric s (rate o D) (2*k) := by
  have e : gap o s k = fun x : ι → A =>
      ∑ t ∈ powersetCard (2*k) s, bit (∀ i ∈ t, x i ≠ o) := by
    funext x; exact active_choose s (fun i => x i ≠ o) _
  rw [e,(Law.family D).sum (powersetCard (2*k) s) (fun t x => bit (∀ i ∈ t, x i ≠ o))]
  refine sum_congr rfl ?_
  intro t _
  simp_rw [bit_prod]
  exact Law.family_sub D t (fun _ x => bit (x ≠ o))

lemma gap_bound {C : ℝ} (hs : ∑ i ∈ s, rate o D i ≤ C) :
    (Law.family D).E (gap o s k) ≤ C^(2*k) / (2*k).factorial := by
  rw [gap_mean,le_div_iff₀ (by positivity),mul_comm]
  exact (symmetric_bound s _ (rate_nn o D) _).trans
    (pow_le_pow_left₀ (sum_nonneg fun i _ => rate_nn o D i) hs _)

end ProductBr.Block
