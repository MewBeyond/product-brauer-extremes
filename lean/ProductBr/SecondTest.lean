import ProductBr.Deviation

noncomputable section
open Finset
namespace ProductBr.Law

variable {ι Ω Λ : Type} [Fintype Ω] [Fintype Λ] [Fintype ι]

lemma second_expand (P : Law Ω) (f : ι → Ω → ℝ) :
    P.E (fun x => (∑ i, f i x)^2) = ∑ i, ∑ j, P.E (fun x => f i x * f j x) := by
  simp only [sq,sum_mul_sum]
  rw [P.sum univ (fun i x => ∑ j, f i x * f j x)]
  exact sum_congr rfl (fun i _ => P.sum univ (fun j x => f i x * f j x))

theorem second_transfer (P : Law Ω) (D : Law Λ)
    (f : ι → Ω → ℝ) (g : ι → Λ → ℝ) {r : ℝ}
    (h : ∀ i j, |P.E (fun x => f i x * f j x) - D.E (fun y => g i y * g j y)| ≤ r) :
    P.E (fun x => (∑ i, f i x)^2) ≤
      D.E (fun y => (∑ i, g i y)^2) + (Fintype.card ι:ℝ)^2 * r := by
  rw [second_expand,second_expand]
  have hh := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => sub_le_iff_le_add'.mp (_root_.abs_le.mp (h i j)).2))
  rw [sq,mul_assoc]
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] using hh

theorem centered [DecidableEq ι] {W : ι → Type} [∀ i, Fintype (W i)]
    (D : ∀ i, Law (W i)) (f : ∀ i, W i → ℝ) :
    (family D).E (fun x => (∑ i, (f i (x i) - (D i).E (f i)))^2) =
      ∑ i, (D i).variance (f i) := by
  let g := fun i (x : ∀ i, W i) => f i (x i)
  have hv : ∀ i, Reads {i} (g i) := fun i _ _ h => congrArg (f i) (h i (mem_singleton_self _))
  have hd := var_additive (family D) univ g (fun i _ j _ h =>
    separate D (hv i) (hv j) (by simpa using h.symm))
  have he : ∀ i, (family D).variance (g i) = (D i).variance (f i) := by
    intro i
    rw [variance_eq,variance_eq,family_eval D i (f i),family_eval D i (fun z => f i z ^ 2)]
  rw [variance,(family D).sum univ g] at hd
  simp_rw [← sum_sub_distrib,he] at hd
  simpa only [g,family_eval D] using hd

end ProductBr.Law
