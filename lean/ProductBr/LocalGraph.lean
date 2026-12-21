import ProductBr.Pairing
import ProductBr.EdgeDensity

noncomputable section
open Finset
namespace ProductBr.Pairing

variable {V E : Type} [DecidableEq V] (G : Pairing V E)
variable {K : Type} [Field K] {Ω : V → Type} {μ : K} {q d : ℝ}
  (F : ∀ v, Ω v → Profile K)

def event (μ : K) (c : Label) (e : E) (x : ∀ v, Ω v) : Prop :=
  Profile.hits μ c (F (G.l e) (x (G.l e))) (F (G.r e) (x (G.r e)))

lemma event_read (μ : K) (c : Label) (e : E) :
    Reads (G.ends e) (fun x => bit (G.event F μ c e x)) := by
  intro x y h
  simp only [event,h (G.l e) (by simp),h (G.r e) (by simp)]

variable [∀ v, Fintype (Ω v)] {D : ∀ v, Law (Ω v)}

lemma end_bound (h : ∀ v, Profile.Regular (D v) (F v) q d)
    {v : V} {e : E} (hv : v ∈ G.ends e) (x : ∀ v, Ω v) (c : Label) (μ : K) :
    (D v).pr (fun z => G.event F μ c e (Function.update x v z)) ≤ 4*d/q := by
  rcases (G.mem _ _).mp hv with rfl | rfl
  · simp only [event,Function.update_self,Function.update_of_ne (G.ne e).symm]
    exact (Law.pr_mono _ (fun _ hh => (Profile.hits_symm _ _ _ _).mp hh)).trans
      ((h _).frozen ((h _).size (x (G.r e))) μ c)
  simp only [event,Function.update_self,Function.update_of_ne (G.ne e)]
  exact (h _).frozen ((h _).size (x (G.l e))) μ c

variable [Fintype V]

lemma center_bound (h : ∀ v, Profile.Regular (D v) (F v) q d)
    {v : V} {e : E} (hv : v ∈ G.ends e) (z : Ω v) (c : Label) (μ : K) :
    (Law.family D).pr (fun x => G.event F μ c e (Function.update x v z)) ≤ 4*d/q := by
  unfold Law.pr
  rcases (G.mem _ _).mp hv with rfl | rfl
  · simp only [event,Function.update_self,Function.update_of_ne (G.ne e).symm]
    rw [Law.family_eval D (G.r e) (fun y => bit (Profile.hits μ c (F _ z) (F _ y)))]
    exact (h _).frozen ((h _).size z) μ c
  simp only [event,Function.update_self,Function.update_of_ne (G.ne e)]
  rw [Law.family_eval D (G.l e) (fun y => bit (Profile.hits μ c (F _ y) (F _ z)))]
  exact (Law.pr_mono _ (fun _ hh => (Profile.hits_symm _ _ _ _).mp hh)).trans
    ((h _).frozen ((h _).size z) μ c)

lemma hit_bound (h : ∀ v, Profile.Regular (D v) (F v) q d) (c : Label) (μ : K) (e : E) :
    (Law.family D).pr (G.event F μ c e) ≤ 4*d/q := by
  rw [Law.pr_condition D (G.l e)]
  exact Law.upper _ (fun z => G.center_bound F h (e:=e) (by simp) z c μ)

theorem adjacent (h : ∀ v, Profile.Regular (D v) (F v) q d)
    {e f : E} (hne : e ≠ f) (c c' : Label) (μ : K) :
    (Law.family D).pr (fun x => G.event F μ c e x ∧ G.event F μ c' f x) ≤
      20*d^2/q^2 := by
  obtain ⟨v,he,hf⟩ := G.wing hne
  have hd : 0 ≤ d := le_trans zero_le_one (h v).hd
  have hq : 0 ≤ q := by linarith [(h v).hq]
  refine (Law.wing_bound D v _ _ (fun x => G.end_bound F h he x c μ) ?_).trans ?_
  · intro x z
    have hn := not_or.mp (mt (G.mem v f).mpr hf)
    simp only [event,Function.update_of_ne (Ne.symm hn.1),Function.update_of_ne (Ne.symm hn.2)]
  refine (mul_le_mul_of_nonneg_left (G.hit_bound F h c' μ f) (by positivity)).trans ?_
  rw [show 4*d/q*(4*d/q) = 16*d^2/q^2 by ring]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg d]) (sq_nonneg q)

theorem density_bound [Fintype K] [NeZero (2:K)] (hq : (Fintype.card K:ℝ) = q)
    (hμ : μ ≠ 0) (h : ∀ v, Profile.Regular (D v) (F v) q d) (c : Label) (e : E) :
    |(Law.family D).pr (G.event F μ c e) - density c/q| ≤ 20*d^2/q^2 := by
  unfold event
  rw [Law.pair_test D (G.ne e) (fun x y => Profile.hits μ c (F _ x) (F _ y))]
  exact (h _).marginal (h _) hq hμ c

theorem marks (h : ∀ v, Profile.Regular (D v) (F v) q d)
    {b c : Bool} (hne : b ≠ c) (μ : K) (e : E) :
    (Law.family D).pr (fun x => G.event F μ (some b) e x ∧ G.event F μ (some c) e x) ≤
      20*d^2/q^2 := by
  unfold event
  rw [Law.pair_test D (G.ne e) (fun x y => Profile.hits μ (some b) (F _ x) (F _ y) ∧
    Profile.hits μ (some c) (F _ x) (F _ y))]
  exact (h _).double (h _) hne μ

end ProductBr.Pairing
