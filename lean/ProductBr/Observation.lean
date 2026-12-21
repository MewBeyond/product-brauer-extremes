import ProductBr.ConditionalRate

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F)
variable (A : S.E → S.sample → Prop)

def tallyOn (s : Finset S.E) (x : S.sample) := ∑ e ∈ s, bit (A e x)
def total (x : S.sample) := S.tallyOn A univ x
def pinnedPr (e : S.E) (v : S.V) (y : S.Ω v) :=
  S.P.pr fun x => A e (Function.update x v y)

def event (c : Label) (b : Bool) (z : ℝ) (e : S.E) (x : S.sample) :=
  S.edgeTest c e b z x

lemma event_reads (c : Label) (b : Bool) (z : ℝ) (e : S.E) :
    Reads (S.graph.ends e) (fun x => bit (S.event c b z e x)) := by
  intro x y h
  simp only [event,edgeTest,S.W_reads c e x y h]

structure Estimates (L U J ε : ℝ) : Prop where
  reads (e : S.E) : Reads (S.graph.ends e) (fun x => bit (A e x))
  single (e : S.E) : L ≤ S.P.pr (A e) ∧ S.P.pr (A e) ≤ U
  pair (e f : S.E) : e ≠ f → f ∈ S.graph.near e → S.P.pr (fun x => A e x ∧ A f x) ≤ J
  frozen (e : S.E) (v : S.V) : v ∈ S.graph.ends e →
    (S.U v).pr (fun y => S.pinnedPr A e v y < L) ≤ ε

end ProductBr.Study
