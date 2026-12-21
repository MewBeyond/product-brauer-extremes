import ProductBr.Geometry

noncomputable section
open Finset Real
namespace ProductBr.Study

open scoped Classical

variable {d F : ℕ} (S : Study d F)
variable {ι : Type} (L : PrimeList ι) (a : ∀ i, goodPrime (L.p i) S.Q)
variable (c : Label) (e : S.E) (v : S.V) (z : S.Ω v)

def fromBoard (c : Label) (e : S.E) (i : ι) (x : S.board L a i) : Prop :=
  S.graph.event (fun _ => id) (S.Q : (S.site _ (a i)).K) c e x

def inserted (i : ι) (b : Profile (S.site _ (a i)).K) (x : S.board L a i) : Bool :=
  decide (S.fromBoard L a c e i (Function.update x v b))

def frozen (i : ι) : S.board L a i → Bool :=
  S.inserted L a c e v i ((S.site _ (a i)).realData v z)

def given (i : ι) : ℝ :=
  (S.model L a (S.frozen L a c e v z) i).pr (· = true)

def chance (i : ι) (x : S.board L a i) : ℝ :=
  (S.bench L a i).pr fun y => S.inserted L a c e v i (x v) (S.ideal L a i y) = true

lemma chance_actual (i : ι) (x : S.sample) :
    S.chance L a c e v i (S.actual L a i x) = S.given L a c e v (x v) i :=
  by rw [given,model,Law.map_pr]; rfl

lemma actual_update (i : ι) (x : S.sample) :
    S.actual L a i (Function.update x v z) =
      Function.update (S.actual L a i x) v ((S.site _ (a i)).realData v z) := by
  funext w
  by_cases h : w = v
  · subst w; simp [actual]
  simp [h,actual]

lemma frozen_actual (i : ι) (x : S.sample) :
    S.frozen L a c e v z i (S.actual L a i x) = true ↔
      S.localHit (L.p i) (a i) c e (Function.update x v z) := by
  rw [frozen,inserted,decide_eq_true_eq,← S.actual_update]
  rfl

lemma ideal_update (i : ι) (y : S.player L a i) (w : (S.site _ (a i)).draw v) :
    S.ideal L a i (Function.update y v w) =
      Function.update (S.ideal L a i y) v ((S.site _ (a i)).ideal v w) := by
  funext u
  by_cases h : u = v
  · subst u; simp [ideal]
  simp [h,ideal]

lemma ideal_inserted (i : ι) (y : S.player L a i) (w : (S.site _ (a i)).draw v) :
    S.inserted L a c e v i ((S.site _ (a i)).ideal v w) (S.ideal L a i y) = true ↔
      S.graph.event (S.site _ (a i)).ideal S.Q c e (Function.update y v w) := by
  rw [inserted,decide_eq_true_eq,← S.ideal_update]
  rfl

lemma given_bound (hv : v ∈ S.graph.ends e) (i : ι) :
    S.given L a c e v z i ≤ 4*d/L.norm i := by
  let Z := S.site _ (a i)
  rw [given,model,Law.map_pr]
  refine le_trans (le_of_eq ?_) (S.graph.center_bound Z.ideal
    (Z.regular (a i) S.hd S.bounded) hv (Z.matrix v z) c S.Q)
  exact Law.pr_cong _ fun y => S.ideal_inserted L a c e v i y (Z.matrix v z)

theorem frozen_levels [Fintype ι] [DecidableEq ι] {h : ℕ} {C : ℝ}
    (geo : S.Level h C) (hk : 2 ≤ h) :
    Levels (S.data L a (S.frozen L a c e v z))
      (Law.family (S.model L a (S.frozen L a c e v z)))
      (fun i => C * L.cost i) (S.remainder C) := by
  refine S.transfer L a geo (S.graph.ends e) (by simpa) _ ?_
  intro i x y he
  have hu : ∀ w ∈ S.graph.ends e, ∀ b, Function.update x v b w = Function.update y v b w := by
    intro w hw b
    by_cases ht : w = v
    · subst w; simp
    simp [ht,he w hw]
  simp only [frozen,inserted,fromBoard,Pairing.event,
    hu _ (by simp : S.graph.l e ∈ _), hu _ (by simp : S.graph.r e ∈ _)]

end ProductBr.Study
