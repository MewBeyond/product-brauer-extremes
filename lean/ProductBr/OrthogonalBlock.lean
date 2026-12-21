import ProductBr.Plane

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ : K}

def block (a : Sim (plane K) μ) (b : Sim J μ) : Sim J.plusPlane μ where
  e := a.e.prodCongr b.e
  sim x y := by
    change (plane K).B (a.e x.1) (a.e y.1) + J.B (b.e x.2) (b.e y.2) = _
    rw [a.sim,b.sim,← mul_add]
    rfl

lemma block_apply (a : Sim (plane K) μ) (b : Sim J μ) (x : K × K) (y : V) :
    (block a b).e (x,y) = (a.e x,b.e y) := rfl

lemma block_T (a : Sim (plane K) μ) (b : Sim J μ) (x : K × K) (y : V) :
    T (block a b) (x,y) = (Plane.tr a • x,T b y) := by
  exact congrArg (fun t => (t,T b y)) (Plane.T_eq a x)

lemma block_injective :
    Function.Injective (fun z : Sim (plane K) μ × Sim J μ => block z.1 z.2) := by
  intro x y h
  refine Prod.ext (Sim.ext fun v => ?_) (Sim.ext fun v => ?_)
  · exact congrArg (fun g : Sim J.plusPlane μ => (g.e (v,0)).1) h
  · exact congrArg (fun g : Sim J.plusPlane μ => (g.e (0,v)).2) h

lemma linear_plane (a : Sim (plane K) μ) (b : Sim J μ) :
    linearHit (block a b) (Plane.tr a) := by
  refine ⟨((1,0),0),by simp,?_⟩
  rw [block_T,zero_T]
  simp

lemma good_kernel {a : Sim (plane K) μ} {b : Sim J μ}
    (hb : ¬linearHit b (Plane.tr a)) {x : (K × K) × V}
    (hx : T (block a b) x = (Plane.tr a) • x) : x.2 = 0 := by
  obtain ⟨x,y⟩ := x
  rw [block_T] at hx
  by_contra h
  exact hb ⟨y,h,congrArg Prod.snd hx⟩

def isometry [Fintype V] (f : V →ₗ[K] V) (hf : ∀ x y, J.B (f x) (f y) = J.B x y) :
    Sim J 1 :=
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    exact J.perfect x fun y => by rw [← hf,hx,J.zero]
  ⟨LinearEquiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩,
    fun x y => by rw [LinearEquiv.ofBijective_apply,LinearEquiv.ofBijective_apply,hf,one_mul]⟩

lemma stabilizer [Fintype K] [Fintype V] (g : Sim J.plusPlane 1)
    (h : ∀ x, (g.e (x,0)).2 = 0) :
    ∃ a : Sim (plane K) 1, ∃ b : Sim J 1, g = block a b := by
  let f := (LinearMap.fst K (K × K) V).comp
    (g.e.toLinearMap.comp (LinearMap.inl K (K × K) V))
  have hf : ∀ x y, (plane K).B (f x) (f y) = (plane K).B x y := by
    intro x y
    have e := g.sim (x,0) (y,0)
    simp only [plusPlane,h,zero,add_zero,one_mul] at e
    exact e
  let a := isometry f hf
  have ha : ∀ x, g.e (x,0) = (a.e x,0) := fun x => Prod.ext rfl (h x)
  have hb : ∀ y, (g.e (0,y)).1 = 0 := by
    intro y
    apply (plane K).perfect
    intro z
    obtain ⟨x,rfl⟩ := a.e.surjective z
    have e := g.sim (0,y) (x,0)
    rw [ha] at e
    simpa only [plusPlane,zero,zeroR,add_zero,mul_zero] using e
  let r := (LinearMap.snd K (K × K) V).comp
    (g.e.toLinearMap.comp (LinearMap.inr K (K × K) V))
  have hr : ∀ x y, J.B (r x) (r y) = J.B x y := by
    intro x y
    have e := g.sim (0,x) (0,y)
    simp only [plusPlane,hb,zero,zero_add,one_mul] at e
    exact e
  let b := isometry r hr
  have hb' : ∀ y, g.e (0,y) = (0,b.e y) := fun y => Prod.ext (hb y) rfl
  refine ⟨a,b,Sim.ext ?_⟩
  rintro ⟨x,y⟩
  conv => lhs; rw [show (x,y) = (x,(0:V)) + ((0:K × K),y) by simp,map_add,ha,hb']
  simp [block_apply]

end ProductBr.Form
