import ProductBr.Typical
import ProductBr.QuadraticScale

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr

structure Run {α : Type} (l : Filter α) {d F : ℕ} (S : α → Study d F)
    (B : α → ℝ) (c : Label) (b : Bool) (z : α → ℝ) (w : ℝ) : Prop where
  family : Regime l S
  time : Track l (fun i => (S i).Q) B
  test : Tilt.Aim l B (fun i => density c*(S i).T) z b w

namespace Run

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F}
  {B z : α → ℝ} {c : Label} {b : Bool} {w : ℝ} (H : Run l S B c b z w)
include H

theorem pull {β : Type} {n : Filter β} {u : β → α} (hu : Tendsto u n l) :
    Run n (fun i => S (u i)) (fun i => B (u i)) c b (fun i => z (u i)) w :=
  ⟨H.family.pull hu,H.time.pull hu,H.test.pull hu⟩

lemma speed : Tendsto B l atTop := H.time.speed

lemma single (e : ∀ i, (S i).E) :
    Rate l B (fun i => (S i).P.pr ((S i).edgeTest c (e i) b (z i))) (-w) := by
  let D : ∀ i, Columns Unit (S i).E (density c) :=
    fun i => ⟨fun _ => e i,fun _ => c,fun _ => rfl,fun j k _ _ => Subsingleton.elim j k⟩
  have hh := H.family.log_columns H.time H.test (density_range c) D
  simpa only [Study.values,D,Fintype.card_unit,Nat.cast_one,one_mul,forall_const,
    Study.edgeTest] using hh

lemma double (e f : ∀ i, (S i).E) (hne : ∀ i, e i ≠ f i) :
    Rate l B (fun i => (S i).P.pr (fun x => (S i).edgeTest c (e i) b (z i) x ∧
      (S i).edgeTest c (f i) b (z i) x)) (-2*w) := by
  let D : ∀ i, Columns Bool (S i).E (density c) := fun i =>
    ⟨fun j => if j then f i else e i,fun _ => c,fun _ => rfl,by
      intro j k
      cases j <;> cases k <;> simp [hne i,(hne i).symm]⟩
  have hh := H.family.log_columns H.time H.test (density_range c) D
  simpa [D,Study.values,Study.edgeTest,neg_mul] using hh

end Run

end ProductBr
