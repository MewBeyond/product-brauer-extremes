import ProductBr.Partition

noncomputable section
open Finset Real
namespace ProductBr.Block.Partition

open scoped Classical

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
  {S : Finset ι} (b : Partition S) (o : A) (D : ι → Law A)

lemma clean_mean :
    (Law.family D).E (b.clean o) =
      ∏ j ∈ b.J, (Law.family D).E (emptyTest o (b.B j)) :=
  Law.separate_prod D b.J b.B _ (fun _ _ => empty_reads _ _) b.pairwise

lemma upper_mean :
    (Law.family D).E (b.upper o) =
      ∏ j ∈ b.J, (Law.family D).E (U o (b.B j) (b.depth j)) :=
  Law.separate_prod D b.J b.B _ (fun _ _ => U_reads _ _ _) b.pairwise

lemma debit_mean :
    (Law.family D).E (b.debit o) =
      ∑ j ∈ b.J, (Law.family D).E (gap o (b.B j) (b.depth j)) *
        ∏ i ∈ b.J.erase j, (Law.family D).E (U o (b.B i) (b.depth i)) := by
  unfold debit
  rw [(Law.family D).sum b.J (fun j x => gap o (b.B j) (b.depth j) x *
    ∏ i ∈ b.J.erase j, U o (b.B i) (b.depth i) x)]
  refine sum_congr rfl fun j hj => ?_
  have h : Reads ((b.J.erase j).biUnion b.B)
      (fun x => ∏ i ∈ b.J.erase j, U o (b.B i) (b.depth i) x) := by
    intro x y he
    exact prod_congr rfl fun i hi => U_reads _ _ _ x y fun k hk =>
      he k (mem_biUnion.mpr ⟨i,hi,hk⟩)
  have hd : Disjoint (b.B j) ((b.J.erase j).biUnion b.B) := by
    apply disjoint_left.mpr
    intro a ha hm
    obtain ⟨i,hi,h'⟩ := mem_biUnion.mp hm
    exact disjoint_left.mp (b.pairwise j hj i (mem_erase.mp hi).2
      (mem_erase.mp hi).1.symm) ha h'
  rw [Law.separate D (gap_reads o (b.B j) (b.depth j)) h hd]
  rw [Law.separate_prod D (b.J.erase j) b.B
    (fun i => U o (b.B i) (b.depth i)) (fun _ _ => U_reads _ _ _)
    (fun i hi k hk => b.pairwise i (mem_erase.mp hi).2 k (mem_erase.mp hk).2)]

omit [Fintype ι] [Fintype A] in
lemma clean_reads : Reads (b.J.biUnion b.B) (b.clean o) := by
  intro x y h
  exact prod_congr rfl fun j hj => empty_reads _ _ x y fun i hi =>
    h i (mem_biUnion.mpr ⟨j,hj,hi⟩)

omit [Fintype ι] [Fintype A] in
lemma lower_reads : Reads (b.J.biUnion b.B) (b.lower o) := by
  intro x y h
  have he : ∀ j ∈ b.J, ∀ i ∈ b.B j, x i = y i :=
    fun j hj i hi => h i (mem_biUnion.mpr ⟨j,hj,hi⟩)
  unfold lower upper debit
  congr 1
  · exact prod_congr rfl fun j hj => U_reads _ _ _ x y (he j hj)
  refine sum_congr rfl fun j hj => ?_
  rw [gap_reads o (b.B j) (b.depth j) x y (he j hj)]
  exact congrArg (_ * ·) (prod_congr rfl fun i hi =>
    U_reads _ _ _ x y (he i (mem_erase.mp hi).2))

omit [Fintype ι] in
lemma outside_all : Disjoint S (b.J.biUnion b.B) := by
  apply disjoint_left.mpr
  intro i hi h
  obtain ⟨j,hj,hm⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (b.outside j hj) hi hm

lemma relative (e : ℕ → ℝ) (he : ∀ i ∈ b.J, 0 ≤ e i)
    (hd : ∀ j ∈ b.J, (Law.family D).E (gap o (b.B j) (b.depth j)) ≤
      e j * (Law.family D).E (emptyTest o (b.B j))) :
    (Law.family D).E (b.clean o) - (Law.family D).E (b.lower o) ≤
      (∑ j ∈ b.J, e j) * exp (∑ j ∈ b.J, e j) * (Law.family D).E (b.clean o) := by
  let P := Law.family D
  have huv : P.E (b.clean o) ≤ P.E (b.upper o) :=
    P.mono fun x => prod_le_prod (fun _ _ => bit_nn _) (fun _ _ => empty_upper _ _ _ x)
  have ed : P.E (b.debit o) ≤
      (∑ j ∈ b.J, e j) * exp (∑ j ∈ b.J, e j) * P.E (b.clean o) := by
    unfold P
    rw [b.debit_mean,b.clean_mean]
    refine error_prod_sum b.J _ _ _
      e (fun _ _ => P.nonneg fun _ => bit_nn _)
      (fun _ _ => P.mono (empty_upper _ _ _)) ?_ hd he
    intro i hi
    rw [← Law.sub]
    exact P.mono (sandwich _ _ _ (b.pos i hi))
  change P.E (b.clean o) - P.E (fun x => b.upper o x - b.debit o x) ≤ _
  rw [P.sub]
  exact (show P.E (b.clean o) - (P.E (b.upper o) - P.E (b.debit o)) ≤
    P.E (b.debit o) by linarith).trans ed

lemma localized (H : (ι → A) → Prop) (e : ℕ → ℝ) (he : ∀ i ∈ b.J, 0 ≤ e i)
    (hd : ∀ j ∈ b.J, (Law.family D).E (gap o (b.B j) (b.depth j)) ≤
      e j * (Law.family D).E (emptyTest o (b.B j))) :
    (Law.family D).pr (fun x => H x ∧ support o x = S) -
      (Law.family D).E (fun x => tag o H S x * b.lower o x) ≤
      (∑ j ∈ b.J, e j) * exp (∑ j ∈ b.J, e j) *
        (Law.family D).pr (fun x => H x ∧ support o x = S) := by
  unfold Law.pr
  simp_rw [← b.exact_word o H]
  rw [Law.separate D (tag_reads _ _ _) (b.clean_reads o) b.outside_all,
      Law.separate D (tag_reads _ _ _) (b.lower_reads o) b.outside_all,
      ← mul_sub, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b.relative o D e he hd)
    ((Law.family D).nonneg fun _ => bit_nn _)

end ProductBr.Block.Partition
