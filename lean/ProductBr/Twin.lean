import ProductBr.TraceOperator

noncomputable section
open Finset
namespace ProductBr.Form

open scoped Classical

variable {K V L : Type} [Field K] [AddCommGroup V] [Module K V] [Field L] [Algebra K L]
  {μ : K} {J : Form K V} {a : L}
  {M : Type} [Field M] [Algebra K M] {b : M}

/-- A choice of two simple summands with orthogonal images. -/
structure Twin (J : Form K V) (μ : K) (a : L) (b : M) where
  left : Frame J μ a
  right : Frame J μ b
  sep : Function.Injective (left.w.coprod right.w)
  perp : ∀ x y, J.B (left.w x) (right.w y) = 0

namespace Twin
lemma ext {w w' : Twin J μ a b} (h : w.left = w'.left) (k : w.right = w'.right) :
    w = w' := by
  cases w; cases w'; congr

instance finite [Fintype V] [Fintype L] [Fintype M] : Fintype (Twin J μ a b) :=
  Fintype.ofInjective (fun t => (t.left,t.right)) fun _ _ h =>
    ext (congrArg Prod.fst h) (congrArg Prod.snd h)

def W (t : Twin J μ a b) := t.left.w.coprod t.right.w

lemma inj : Function.Injective (W (J := J) (μ := μ) (a := a) (b := b)) := by
  intro t u h
  refine ext (Frame.ext ?_) (Frame.ext ?_)
  · ext x
    simpa [W] using DFunLike.congr_fun h (x,0)
  · ext y
    simpa [W] using DFunLike.congr_fun h (0,y)

lemma diagonal (t : Twin J μ a b) (x y : L × M) :
    J.B (t.W x) (t.W y) = t.left.D x.1 y.1 + t.right.D x.2 y.2 := by
  simp only [W,LinearMap.coprod_apply,J.add,J.addR,t.perp,J.skew (t.right.w x.2) (t.left.w y.1),
    neg_zero,add_zero,zero_add]
  rfl

lemma gram [NeZero (2:K)] (ha : a ≠ 0) (hb : b ≠ 0) (ga : Generated K a) (gb : Generated K b)
    (s t : Twin J μ a b)
    (h : (s.left.code ha,s.right.code hb) = (t.left.code ha,t.right.code hb))
    (x y : L × M) : J.B (s.W x) (s.W y) = J.B (t.W x) (t.W y) := by
  rw [s.diagonal,t.diagonal]
  exact congrArg₂ (· + ·) (Frame.gram ha ga _ _ (congrArg Prod.fst h) _ _)
    (Frame.gram hb gb _ _ (congrArg Prod.snd h) _ _)

lemma direct {t u : K} (F : Sim J μ) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : rootTrace μ a = algebraMap K L t) (hu : rootTrace μ b = algebraMap K M u)
    (hne : t ≠ u) (f : Frame J μ a) (g : Frame J μ b)
    (hf : ∀ x, F.e (f.w x) = f.w (a*x)) (hg : ∀ y, F.e (g.w y) = g.w (b*y)) :
    Function.Injective (f.w.coprod g.w) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨x,y⟩ h
  change f.w x + g.w y = 0 at h
  have ex := frame_eigen F f hf ha ht x
  have ey := frame_eigen F g hg hb hu (-y)
  rw [map_neg,← eq_neg_iff_add_eq_zero.mpr h] at ey
  have hx : f.w x = 0 := by
    by_contra h0
    exact hne (smul_left_injective K h0 (ex.symm.trans ey))
  rw [hx,zero_add] at h
  exact Prod.ext (f.emb (hx.trans (map_zero _).symm)) (g.emb (h.trans (map_zero _).symm))

lemma witnesses {t u : K} (F : Sim J μ) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : rootTrace μ a = algebraMap K L t) (hu : rootTrace μ b = algebraMap K M u)
    (hne : t ≠ u) (h : Root F a ∧ Root F b) :
    ∃ r : Lˣ × Mˣ → Twin J μ a b, Function.Injective r ∧
      ∀ c x, F.e ((r c).W x) = (r c).W (a*x.1,b*x.2) := by
  obtain ⟨f,hf⟩ := root_frame h.1
  obtain ⟨g,hg⟩ := root_frame h.2
  let r : Lˣ × Mˣ → Twin J μ a b := fun c => {
    left := f.scale c.1
    right := g.scale c.2
    sep := direct F ha hb ht hu hne _ _ (f.scale_eq hf c.1) (g.scale_eq hg c.2)
    perp := fun x y => perpendicular F hne
      (frame_eigen F _ (f.scale_eq hf c.1) ha ht x)
      (frame_eigen F _ (g.scale_eq hg c.2) hb hu y) }
  refine ⟨r,fun _ _ he => Prod.ext (f.scale_inj (congrArg left he))
    (g.scale_inj (congrArg right he)),?_⟩
  intro c x
  simp only [W,r,LinearMap.coprod_apply,map_add,f.scale_eq hf,g.scale_eq hg]

end Twin

end ProductBr.Form
