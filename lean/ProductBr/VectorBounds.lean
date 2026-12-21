import ProductBr.FactorialMoments

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Falling

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def orders (h : ℕ) (j : κ) (k : κ) := if k=j then 2*h+1 else 2*h
def test (h d n : κ → ℕ) := ∏ j, probe (h j) (d j) (n j)

lemma one_difference (h : ℕ) (d n : κ → ℕ) (j : κ) :
    test (fun _ => 2*h) d n - test (orders h j) d n =
      (probe (2*h) (d j) (n j) - probe (2*h+1) (d j) (n j)) *
        ∏ k ∈ univ.erase j, probe (2*h) (d k) (n k) := by
  rw [test,test,← mul_prod_erase _ (fun k => probe (2*h) (d k) (n k)) (mem_univ j),
    ← mul_prod_erase _ (fun k => probe (orders h j k) (d k) (n k)) (mem_univ j),sub_mul]
  congr 2
  · simp [orders]
  apply prod_congr rfl
  exact fun k hk => by rw [orders,if_neg (mem_erase.mp hk).1]

lemma bounds (h : ℕ) (d n : κ → ℕ) :
    test (fun _ => 2*h) d n -
      (∑ j, (test (fun _ => 2*h) d n-test (orders h j) d n)) ≤ bit (n=d) ∧
    bit (n=d) ≤ test (fun _ => 2*h) d n := by
  have hb : bit (n=d) = ∏ j, bit (n j=d j) := by
    simpa only [mem_univ,forall_const,funext_iff] using bit_prod univ (fun j => n j = d j)
  rw [hb]
  refine ⟨sub_le_comm.mp ?_,prod_le_prod (fun _ _ => bit_nn _) (fun _ _ => upper _ _ _)⟩
  simp only [one_difference]
  exact telescope univ (fun j => bit (n j = d j)) (fun j => probe (2*h) (d j) (n j))
    (fun j => probe (2*h) (d j) (n j) - probe (2*h+1) (d j) (n j))
    (fun _ _ => bit_nn _) (fun _ _ => upper _ _ _)
    (fun _ _ => sub_le_sub_left (lower _ _ _) _)

lemma integrated {Ω : Type} [Fintype Ω] (P : Law Ω) (D : Ω → κ → ℕ) (h : ℕ) (d : κ → ℕ) :
    P.E (fun x => test (fun _ => 2*h) d (D x)) -
    (∑ j, (P.E (fun x => test (fun _ => 2*h) d (D x)) -
      P.E (fun x => test (orders h j) d (D x)))) ≤ P.pr (fun x => D x = d) ∧
    P.pr (fun x => D x = d) ≤ P.E (fun x => test (fun _ => 2*h) d (D x)) := by
  simp only [← Law.sub,← Law.sum]
  exact ⟨P.mono fun x => (bounds h d _).1,P.mono fun x => (bounds h d _).2⟩

end ProductBr.Falling
