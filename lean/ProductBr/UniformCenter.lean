import ProductBr.UniformRates

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr.Run

structure Wing {d F : ℕ} (S : Study d F) where
  edge : S.E
  center : S.V
  incident : center ∈ S.graph.ends edge

structure GoodWing {d F : ℕ} (S : Study d F) (c : Label) (C B : ℝ) where
  edge : S.E
  center : S.V
  value : S.Ω center
  incident : center ∈ S.graph.ends edge
  typical : S.goodCenter c edge center value C B

variable {α : Type} {l : Filter α} {d F : ℕ} {S : α → Study d F}
  {B z : α → ℝ} {c : Label} {b : Bool} {w : ℝ} (H : Run l S B c b z w)
include H

lemma sparse {C : ℝ} {h : ℕ} (hc : 1 ≤ C) (geo : ∀ᶠ i in l, (S i).Level h C)
    (hn : 1 ≤ h) :
    ∀ᶠ i in l, ∀ e v, v ∈ (S i).graph.ends e →
      ((S i).U v).pr (fun y => ¬(S i).goodCenter c e v y C (B i)) ≤ exception d (B i) := by
  have hp := fiber_proj l (fun i => Wing (S i))
  have hh := (H.pull hp).rarely (fun p => p.2.edge) (fun p => p.2.center)
    (fun p => p.2.incident) hc (hp.eventually geo) hn
  have he : ∀ᶠ i in l, ∀ j : Wing (S i),
      ((S i).U j.center).pr (fun y =>
        ¬(S i).goodCenter c j.edge j.center y C (B i)) ≤ exception d (B i) :=
    fiber_all.mp hh
  exact he.mono fun i hi e v hv => hi ⟨e,v,hv⟩

lemma pin_limit {C δ : ℝ} {h : ℕ} (hc : 1 ≤ C) (hk : 4*(d:ℝ) ≤ C)
    (geo : ∀ᶠ i in l, (S i).Level h C) (hn : 2 ≤ h) (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ e v (y : (S i).Ω v), v ∈ (S i).graph.ends e →
      (S i).goodCenter c e v y C (B i) →
      exp ((-w-δ)*B i) ≤ (S i).pinned c e v y b (z i) := by
  have hp := fiber_proj l (fun i => GoodWing (S i) c C (B i))
  have hh := (H.pull hp).fixed (fun p => p.2.edge) (fun p => p.2.center)
    (fun p => p.2.value) (fun p => p.2.incident) hc hk (hp.eventually geo) hn
    (fun p => p.2.typical)
  have he : ∀ᶠ i in l, ∀ j : GoodWing (S i) c C (B i),
      exp ((-w-δ)*B i) ≤ (S i).pinned c j.edge j.center j.value b (z i) :=
    fiber_all.mp ((hh.bracket (H.speed.comp hp) hδ).mono fun _ h => h.1)
  exact he.mono fun i hi e v y hv hy => hi ⟨e,v,y,hv,hy⟩

theorem uniform {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, (S i).Estimates ((S i).event c b (z i)) (exp ((-w-δ)*B i))
      (exp ((-w+δ)*B i)) (exp ((-2*w+δ)*B i)) (exception d (B i)) := by
  obtain ⟨C,hc,hk,_,geo⟩ := H.family.budget 1
  filter_upwards [H.margins hδ,H.pairs hδ,H.sparse hc geo (by norm_num),
    H.pin_limit hc hk geo (by norm_num) hδ] with i hs hp he ht
  refine ⟨(S i).event_reads c b (z i),hs,(fun e f h _ => hp e f h),fun e v hv => ?_⟩
  exact ((S i).U v).pr_mono (fun y hy hg => not_lt.mpr (ht e v y hv hg) hy)
    |>.trans (he e v hv)

end ProductBr.Run
