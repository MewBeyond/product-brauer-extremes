import ProductBr.VectorWeights
import ProductBr.Glue

noncomputable section
open Finset Real
namespace ProductBr.Poi

variable {κ : Type} [Fintype κ] [DecidableEq κ] {P : Law (Finset κ)}
  {r q C s : ℝ} (N : ℕ)

lemma zero_one (f : (κ → Cap N) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    f (encode N ∅) + ∑ j : κ, f (encode N {j}) ≤ ∑ x, f x := by
  let E : κ → (κ → Cap N) := fun j => encode N {j}
  have hi : Function.Injective E := fun _ _ h =>
    singleton_injective ((encode_inj N) h)
  have hn : encode N (∅ : Finset κ) ∉ univ.image E := by
    intro h
    obtain ⟨j,_,he⟩ := mem_image.mp h
    exact singleton_ne_empty _ (encode_inj N he)
  have ht := sum_le_sum_of_subset_of_nonneg
    (subset_univ (insert (encode N (∅:Finset κ)) (univ.image E))) (fun x _ _ => hf x)
  rw [sum_insert hn,sum_image hi.injOn] at ht
  exact ht

def matchValue (S T : Law (κ → Cap N)) (s : ℝ) :=
  ∑ x, Joint.common S T x * exp (s * amount x)

theorem match_value (h : Pattern P q r C) (s : ℝ) :
    1 - Fintype.card κ * (r+C/q^2) +
      Fintype.card κ * ((r-(Fintype.card κ+1)*(C+1)/q^2)*exp s) ≤
      matchValue N (encoded N P) (vector N κ h.main) s := by
  let S := encoded N P
  let T := vector N κ h.main
  let f := fun x => Joint.common S T x * exp (s*amount x)
  refine le_trans ?_ (zero_one N f (fun x =>
      mul_nonneg (le_min (S.nn x) (T.nn x)) (exp_pos _).le))
  apply add_le_add
  · simpa [f] using cover_zero N h
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j _ => by
    simpa only [f,total_encoded,card_singleton,Nat.cast_one,mul_one,card_univ] using
      mul_le_mul_of_nonneg_right (cover_one N h j) (exp_pos s).le

lemma pos_left {A B : Law (κ → Cap N)} (J : Joint A B)
    (x y : κ → Cap N) (h : 0 < J.dist.w (x,y)) : 0 < A.w x := by
  by_contra! h0
  exact (J.zero_row x (le_antisymm h0 (A.nn _)) y).not_gt h

lemma weight_mono {Ω : Type} [Fintype Ω] (D : Law Ω) (f g : Ω → ℝ)
    (h : ∀ x, 0 < D.w x → f x ≤ g x) : D.E f ≤ D.E g := by
  refine sum_le_sum fun x _ => ?_
  rcases (D.nn x).eq_or_lt with he|he
  · rw [← he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x he) he.le

def vectorCost (P : Law (Finset κ)) (hr : 0 ≤ r) (s : ℝ) :=
  (Joint.maximal (encoded N P) (vector N κ hr)).dist.E (fun z => exp (s * dist z.1 z.2))

lemma weighted_gap (P : Law (Finset κ)) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    vectorCost N P hr s ≤ 1 + exp (s * Fintype.card κ) *
      (exp (Fintype.card κ * r * (exp s-1)) -
        matchValue N (encoded N P) (vector N κ hr) s) := by
  let A := encoded N P
  let B := vector N κ hr
  let J := Joint.maximal A B
  let f := fun y : κ → Cap N => exp (s * amount y)
  let a := exp (s * Fintype.card κ)
  have he : J.dist.E (fun z => f z.2 * bit (z.1 = z.2)) = matchValue N A B s := by
    rw [Joint.matching]
    simp only [J,Joint.diagonal,matchValue,f]
  have h1 : vectorCost N P hr s ≤ J.dist.E
      (fun z => 1 + a * (f z.2 - f z.2 * bit (z.1 = z.2))) := by
    refine weight_mono J.dist _ _ ?_
    rintro ⟨x,y⟩ hp
    by_cases e : x = y
    · subst y; simp
    simp only [bit_no e,mul_zero,sub_zero]
    have h2 : dist x y ≤ Fintype.card κ + amount y :=
      (dist_le x y).trans (add_le_add (support N P x (pos_left N J _ _ hp)) le_rfl)
    refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hs)).trans ?_
    rw [mul_add,exp_add]
    exact le_add_of_nonneg_left zero_le_one
  rw [J.dist.add,J.dist.const,J.dist.mul,J.dist.sub,J.right,he] at h1
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (vector_mgf N κ hr hs) le_rfl) (exp_pos _).le))

lemma coarse_cost (P : Law (Finset κ)) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    vectorCost N P hr s ≤ exp (s * Fintype.card κ + Fintype.card κ * r * (exp s-1)) := by
  let J := Joint.maximal (encoded N P) (vector N κ hr)
  let f := fun y : κ → Cap N => exp (s*amount y)
  have ht : vectorCost N P hr s ≤ J.dist.E
      (fun z => exp (s * Fintype.card κ) * f z.2) := by
    refine weight_mono J.dist _ _ ?_
    rintro ⟨x,y⟩ hp
    simp only [f,← exp_add,← mul_add,exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((dist_le x y).trans
      (add_le_add (support N P x (pos_left N J _ _ hp)) le_rfl)) hs
  rw [J.dist.mul,J.right] at ht
  rw [exp_add]
  exact ht.trans (mul_le_mul_of_nonneg_left (vector_mgf N κ hr hs) (exp_pos _).le)

end ProductBr.Poi
