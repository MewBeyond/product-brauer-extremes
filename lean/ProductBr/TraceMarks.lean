import ProductBr.QuadraticCounts

noncomputable section
open Finset
namespace ProductBr.Quadratic

open scoped Classical
variable {K : Type} [Field K]

def delta (μ t : K) := t^2-4*μ

def mark (b : Bool) (μ t : K) : Prop :=
  delta μ t ≠ 0 ∧ (IsSquare (delta μ t) ↔ b = true)

lemma incompatible (μ t : K) : ¬ (mark true μ t ∧ mark false μ t) := by
  simp [mark]; tauto

lemma partition (μ t : K) :
    bit (mark true μ t) + bit (mark false μ t) + bit (delta μ t = 0) = 1 := by
  by_cases h : delta μ t = 0
  · simp [mark,h]
  by_cases a : IsSquare (delta μ t) <;> simp [mark,h,a]

variable [NeZero (2:K)]

lemma discr_iff (μ t a : K) : a*(t-a) = μ ↔ (2*a-t)^2 = delta μ t := by
  unfold delta
  have h2 : (2:K) ≠ 0 := NeZero.ne _
  constructor
  · intro h; linear_combination -4*h
  intro h
  apply mul_left_cancel₀ (pow_ne_zero 2 h2)
  linear_combination -h

lemma roots_square {μ t r : K} (he : delta μ t = r^2) (a : K) :
    a*(t-a) = μ ↔ a = (r+t)/2 ∨ a = (-r+t)/2 := by
  rw [discr_iff,he,sq_eq_sq_iff_eq_or_eq_neg,sub_eq_iff_eq_add,sub_eq_iff_eq_add,
    eq_div_iff (NeZero.ne _),eq_div_iff (NeZero.ne _),mul_comm a]

variable [Fintype K]

lemma character (μ t : K) :
    count μ t = 1 + bit (mark true μ t) - bit (mark false μ t) := by
  by_cases h : delta μ t = 0
  · simp only [mark,h,ne_eq,not_true_eq_false,false_and,bit_no,not_false_eq_true,
      add_zero,sub_zero]
    apply unique_bit (t/2)
    exact fun a => by simpa using roots_square (μ := μ) (t := t) (r := 0) (by simpa using h) a
  by_cases hx : IsSquare (delta μ t)
  · obtain ⟨r,he⟩ := hx.exists_sq
    have hr : (r+t)/2 ≠ (-r+t)/2 := by
      intro hh
      have e : r = -r := add_right_cancel ((div_left_inj' (NeZero.ne _)).mp hh)
      have er : r = 0 := (mul_eq_zero.mp (show 2*r = 0 by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)).resolve_left (NeZero.ne _)
      exact h (by rw [he,er]; simp)
    have hb : ∀ a, bit (a*(t-a) = μ) =
        bit (a = (r+t)/2) + bit (a = (-r+t)/2) := by
      intro a
      rw [roots_square he a]
      by_cases h1 : a = (r+t)/2
      · simp [h1,hr]
      simp [h1]
    unfold count
    simp_rw [hb]
    rw [sum_add_distrib]
    simp [mark,h,hx,bit]
  have hn : ∀ a, ¬a*(t-a) = μ := by
    intro a ha
    exact hx ((isSquare_iff_exists_sq _).mpr ⟨_,(discr_iff _ _ a |>.mp ha).symm⟩)
  simp [count,mark,h,hx,hn]

omit [NeZero (2:K)] in
lemma exceptions (μ : K) : (∑ t, bit (delta μ t = 0)) ≤ 2 := by
  by_cases he : ∃ t, delta μ t = 0
  · obtain ⟨a,ha⟩ := he
    have h : ∀ t : K, bit (delta μ t = 0) ≤ bit (t = a) + bit (t = -a) := by
      intro t
      exact (bit_mono (fun ht => sq_eq_sq_iff_eq_or_eq_neg.mp
        ((sub_eq_zero.mp ht).trans (sub_eq_zero.mp ha).symm))).trans (bit_or_le _ _)
    refine (sum_le_sum (s := univ) fun t _ => h t).trans ?_
    rw [sum_add_distrib]
    simp [bit]; norm_num
  push_neg at he
  simp [he]

lemma balance {μ : K} (hμ : μ ≠ 0) (b : Bool) :
    |(∑ t, bit (mark b μ t)) - (Fintype.card K:ℝ)/2| ≤ 2 := by
  have h := total hμ
  simp_rw [character] at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one] at h
  have e := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun t _ => partition μ t)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one] at e
  have hn := sum_nonneg (s := univ) fun t _ => bit_nn (delta μ t = 0)
  cases b <;> rw [abs_le] <;> constructor <;> linarith [exceptions μ]

end ProductBr.Quadratic
