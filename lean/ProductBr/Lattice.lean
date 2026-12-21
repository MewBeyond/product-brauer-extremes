import ProductBr.Cell

noncomputable section
open Real Finset
namespace ProductBr.Normal

def band (b : Bool) (t x y : ℝ) (n : ℕ) := x < loc b t n ∧ loc b t n ≤ y

lemma upper_round {x t : ℝ} (ht : 0 < t) (hx : -t ≤ x) :
    let m := ⌊t^2+x*t⌋₊+1
    x-1/t ≤ loc true t m - 1/t ∧ loc true t m - 1/t ≤ x ∧
    ∀ k, x < loc true t k ↔ m ≤ k := by
  intro m
  have h0 : 0 ≤ t^2+x*t := by nlinarith
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (t^2+x*t)
  simp only [m,loc,sign,if_true,one_mul,Nat.cast_add,Nat.cast_one]
  refine ⟨?_,?_,?_⟩
  · rw [sub_le_sub_iff_right,le_div_iff₀ ht]; linarith
  · rw [← sub_div,div_le_iff₀ ht]; linarith
  intro k
  rw [lt_div_iff₀ ht,← Nat.lt_iff_add_one_le,← not_le (a:=k),Nat.le_floor_iff h0,not_le]
  constructor <;> intro <;> linarith

lemma lower_round {x t : ℝ} (ht : 0 < t) (hx : x ≤ t) :
    let m := ⌈t^2-x*t⌉₊
    x-1/t ≤ loc false t m ∧ loc false t m ≤ x ∧
    ∀ k, x < loc false t k ↔ k < m := by
  intro m
  have h0 : 0 ≤ t^2-x*t := by nlinarith
  have h1 := Nat.le_ceil (t^2-x*t)
  have h2 := Nat.ceil_lt_add_one h0
  simp only [m,loc,sign,Bool.false_eq_true,if_false,neg_mul,one_mul]
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ ht,sub_mul,div_mul_cancel₀ _ ht.ne']; linarith
  · rw [div_le_iff₀ ht]; linarith
  intro k
  rw [lt_div_iff₀ ht,Nat.lt_ceil]
  constructor <;> intro <;> linarith

theorem lattice (b : Bool) {x t y : ℝ} (ht : 0 < t) (hx : -t ≤ x)
    (hxy : x ≤ y) (hy : y ≤ t) :
    ∃ s : Finset ℕ, (∀ n, n ∈ s ↔ band b t x y n) ∧
      bar x - bar (y-1/t) ≤ ∑ n ∈ s, cell t (loc b t n) ∧
      (∑ n ∈ s, cell t (loc b t n)) ≤ bar (x-1/t) := by
  cases b with
  | true =>
    let m := ⌊t^2+x*t⌋₊+1
    let n := ⌊t^2+y*t⌋₊+1
    obtain ⟨hm,hx',hf⟩ := upper_round ht hx
    obtain ⟨hn,hy',hg⟩ := upper_round ht (hx.trans hxy)
    have hmn : m ≤ n := Nat.add_le_add_right (Nat.floor_mono (by gcongr)) _
    let f := fun j => bar (loc true t j - 1/t)
    have he : ∑ i ∈ Ico m n, cell t (loc true t i) = f m - f n := by
      rw [← neg_sub,← sum_Ico_sub f hmn,← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hh : loc true t (i+1) - 1/t = loc true t i := by
        simp only [loc,sign,if_true,Nat.cast_add,Nat.cast_one]; ring
      simp only [cell,f,hh]; ring
    refine ⟨Ico m n,?_,he.symm ▸ ?_,he.symm ▸ ?_⟩
    · intro j; simp only [mem_Ico,band,hf,← not_lt (a:=y),hg,not_le,m,n]
    · exact sub_le_sub (down hx') (down hn)
    exact (sub_le_self _ (positive _).le).trans (down hm)
  | false =>
    let m := ⌈t^2-y*t⌉₊
    let n := ⌈t^2-x*t⌉₊
    obtain ⟨hn,hx',hf⟩ := lower_round ht (hxy.trans hy)
    obtain ⟨hm,hy',hg⟩ := lower_round ht hy
    have hmn : m ≤ n := Nat.ceil_mono (by gcongr)
    let f := fun j => bar (loc false t j)
    have he : ∑ i ∈ Ico m n, cell t (loc false t i) = f n - f m := by
      rw [← sum_Ico_sub f hmn]
      refine sum_congr rfl fun i _ => ?_
      have hh : loc false t i - 1/t = loc false t (i+1) := by
        simp only [loc,sign,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_one]; ring
      simp only [cell,f,hh]
    refine ⟨Ico m n,?_,he.symm ▸ ?_,he.symm ▸ ?_⟩
    · intro j; simp only [mem_Ico,band,hf,← not_lt (a:=y),hg,not_lt,m,n,and_comm]
    · exact sub_le_sub (down hx') (down hm)
    exact (sub_le_self _ (positive _).le).trans (down hn)

end ProductBr.Normal
