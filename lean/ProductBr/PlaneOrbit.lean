import ProductBr.OrthogonalBlock

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : Form K V} {μ : K}

/-- A choice of coordinates and block maps. -/
abbrev Choice (J : Form K V) (μ : K) :=
  Sim J.plusPlane 1 × Sim (plane K) μ × Sim J μ

def success (t : K) (z : Choice J μ) : Prop :=
  Plane.tr z.2.1 = t ∧ ¬linearHit z.2.2 t

def assembled (z : Choice J μ) := twist (block z.2.1 z.2.2) z.1

lemma assembled_hits {t : K} {z : Choice J μ} (hz : success t z) :
    linearHit (assembled z) t := by
  rw [← hz.1]
  exact linear_twist (linear_plane _ _) _

lemma stabilizes {t : K} {x y : Choice J μ} (hx : success t x) (hy : success t y)
    (he : assembled x = assembled y) :
    ∀ v, ((relative x.1 y.1 one_ne_zero).e (v,0)).2 = 0 := by
  intro v
  apply good_kernel (a := y.2.1) (b := y.2.2) (by rw [hy.1]; exact hy.2)
  change T (block y.2.1 y.2.2) (y.1.e.symm (x.1.e (v,0))) = _
  apply y.1.e.injective
  rw [← compatible_twist,map_smul,LinearEquiv.apply_symm_apply]
  change T (assembled y) _ = _
  rw [← he,assembled,compatible_twist,block_T,hx.1,hy.1,zero_T]
  simp [relative,← map_smul]

lemma recover_assembled {x y : Choice J μ} (h : x.1 = y.1)
    (he : assembled x = assembled y) : x = y := by
  apply Prod.ext h
  apply block_injective (J := J) (μ := μ)
  apply Sim.ext; intro v
  have h' := congrArg (fun f : Sim J.plusPlane μ => f.e (y.1.e v)) he
  simp only [assembled,h,twist,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at h'
  exact y.1.e.injective h'

lemma rel_inj (g : Sim J 1) :
    Function.Injective (fun h => relative h g one_ne_zero) := by
  intro a b h
  exact Sim.ext fun x => g.e.symm.injective
    (congrArg (fun p : Sim J 1 => p.e x) h)

open scoped Classical
variable [Fintype K] [Fintype V]

theorem fiber_count (t : K) (F : Sim J.plusPlane μ) :
    (univ.filter (fun x : Choice J μ => success t x ∧ assembled x = F)).card ≤
      Fintype.card (Sim (plane K) 1 × Sim J 1) := by
  let s := univ.filter (fun x : Choice J μ => success t x ∧ assembled x = F)
  by_cases h : s.Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨hsz,hez⟩ := (mem_filter.mp hz).2
    have code : ∀ x : s, ∃ p : Sim (plane K) 1 × Sim J 1,
        relative x.val.1 z.1 one_ne_zero = block p.1 p.2 := by
      intro x
      obtain ⟨hx,he⟩ := (mem_filter.mp x.property).2
      obtain ⟨a,b,e⟩ := stabilizer _ (stabilizes hx hsz (he.trans hez.symm))
      exact ⟨(a,b),e⟩
    choose f hf using code
    have hi : Function.Injective f := by
      intro x y hxy
      have e : x.val.1 = y.val.1 :=
        rel_inj z.1 ((hf x).trans (by rw [hxy,← hf y]))
      exact Subtype.ext (recover_assembled e (((mem_filter.mp x.property).2.2).trans
        (mem_filter.mp y.property).2.2.symm))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi
  change s.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

end ProductBr.Form
