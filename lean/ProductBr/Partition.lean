import ProductBr.ProductBounds

noncomputable section
open Finset
namespace ProductBr.Block

open scoped Classical

/-- A disjoint decomposition of the coordinates outside the specified support. -/
structure Partition {ι : Type} (S : Finset ι) where
  J : Finset ℕ
  B : ℕ → Finset ι
  depth : ℕ → ℕ
  pos : ∀ j ∈ J, 0 < depth j
  outside : ∀ j ∈ J, Disjoint S (B j)
  pairwise : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)
  cover : ∀ i, i ∉ S → ∃ j ∈ J, i ∈ B j

variable {ι A : Type}

def support [Fintype ι] (o : A) (x : ι → A) : Finset ι := univ.filter fun i => x i ≠ o

@[simp] lemma mem_support [Fintype ι] {o : A} {x : ι → A} {i : ι} :
    i ∈ support o x ↔ x i ≠ o := by simp [support]

def tag (o : A) (H : (ι → A) → Prop) (S : Finset ι) (x : ι → A) :=
  bit ((∀ i ∈ S, x i ≠ o) ∧ H (fun i => if i ∈ S then x i else o))

lemma tag_reads (o : A) (H : (ι → A) → Prop) (S : Finset ι) : Reads S (tag o H S) := by
  intro x y h
  have he : (fun i => if i ∈ S then x i else o) = fun i => if i ∈ S then y i else o := by
    funext i; by_cases hi : i ∈ S <;> simp [hi,h]
  unfold tag
  rw [he]
  have ha : (∀ i ∈ S, x i ≠ o) ↔ (∀ i ∈ S, y i ≠ o) := by
    exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  rw [ha]

namespace Partition
variable {S : Finset ι} (b : Partition S) (o : A)

def clean (x : ι → A) := ∏ j ∈ b.J, emptyTest o (b.B j) x

def upper (x : ι → A) := ∏ j ∈ b.J, U o (b.B j) (b.depth j) x

def debit (x : ι → A) :=
  ∑ j ∈ b.J, gap o (b.B j) (b.depth j) x *
    ∏ i ∈ b.J.erase j, U o (b.B i) (b.depth i) x

def lower (x : ι → A) := b.upper o x - b.debit o x

lemma clean_eq (x : ι → A) : b.clean o x = bit (∀ i, i ∉ S → x i = o) := by
  simp only [clean,empty_eq,← bit_prod]
  congr 1
  apply propext
  constructor
  · intro h i hi
    obtain ⟨j,hj,hij⟩ := b.cover i hi
    exact h j hj i hij
  intro h j hj i hi
  exact h i (fun h' => disjoint_left.mp (b.outside j hj) h' hi)

lemma lower_bound (x : ι → A) : b.lower o x ≤ b.clean o x := by
  rw [lower,sub_le_comm]
  exact telescope b.J _ _ _
    (fun j _ => bit_nn _) (fun j _ => empty_upper _ _ _ x)
    (fun j hj => sandwich _ _ _ (b.pos j hj) x)

lemma exact_word [Fintype ι] (H : (ι → A) → Prop) (x : ι → A) :
    tag o H S x * b.clean o x = bit (H x ∧ support o x = S) := by
  rw [b.clean_eq,tag,← bit_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨hs,h⟩,he⟩
    have e : (fun i => if i ∈ S then x i else o) = x := by
      funext i; by_cases hi : i ∈ S <;> simp [hi,he]
    rw [e] at h
    refine ⟨h,?_⟩
    ext i
    rw [mem_support]
    exact ⟨fun hi => by_contra fun hh => hi (he i hh), hs i⟩
  rintro ⟨h,rfl⟩
  have e : (fun i => if i ∈ support o x then x i else o) = x := by
    funext i; simp only [mem_support]; split <;> simp_all
  rw [e]
  exact ⟨⟨fun _ hi => mem_support.mp hi,h⟩,fun i hi => by simpa using hi⟩

lemma event_lower [Fintype ι] (H : (ι → A) → Prop) (x : ι → A) :
    tag o H S x * b.lower o x ≤ bit (H x ∧ support o x = S) := by
  rw [← b.exact_word]
  exact mul_le_mul_of_nonneg_left (b.lower_bound o x) (bit_nn _)

end Partition

end ProductBr.Block
