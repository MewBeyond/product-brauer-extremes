import ProductBr.Inversion
import ProductBr.Regime

noncomputable section
open Finset Real Filter Topology
namespace ProductBr.Falling

open scoped Classical

abbrev Slots {κ : Type} (d : κ → ℕ) := Σ j, Fin (d j)

/-- The list of marked columns has no repetitions, but edges assigned
different marks may coincide. -/
abbrev Choice {J : Type} (col : J → Label) (E : Type) :=
  {f : J → E // ∀ i j, f i = f j → col i = col j → i = j}

variable {κ E : Type} (tag : κ → Label) (A : κ → E → Prop)
  (d : κ → ℕ)

def Distinct : Prop := ∀ i j e, tag i = tag j → A i e → A j e → i=j

def tally [Fintype E] (j : κ) := (univ.filter (A j)).card

abbrev plan := Choice (fun j : Slots d => tag j.1) E
abbrev hitPlan := {f : plan tag (E:=E) d // ∀ i, A i.1 (f.val i)}
abbrev selection := ∀ j : κ, (Fin (d j) ↪ {e // A j e})

def unpack (f : hitPlan tag A d) : selection A d := fun j =>
  ⟨fun r => ⟨f.val.val ⟨j,r⟩, f.property ⟨j,r⟩⟩, by
    intro u v h
    have he := f.val.property ⟨j,u⟩ ⟨j,v⟩ (congrArg Subtype.val h) rfl
    exact eq_of_heq (Sigma.mk.inj he).2⟩

def pack (H : Distinct tag A) (g : selection A d) : hitPlan tag A d :=
  ⟨⟨fun i => (g i.1 i.2).val, by
    rintro ⟨i,u⟩ ⟨j,v⟩ he hc
    change (g i u).val = (g j v).val at he
    have h : i = j := H i j (g j v).val hc (he ▸ (g i u).property) (g j v).property
    subst j
    have e : u = v := (g i).injective (Subtype.ext he)
    exact congrArg (Sigma.mk i) e⟩,fun _ => Subtype.property _⟩

def plans (H : Distinct tag A) : hitPlan tag A d ≃ selection A d :=
  ⟨unpack tag A d,pack tag A d H,fun _ => rfl,fun _ => rfl⟩

variable [Fintype κ] [DecidableEq κ] [Fintype E] [DecidableEq E]

lemma count (H : Distinct tag A) :
    (∏ j, ((tally A j).descFactorial (d j) : ℝ)) =
      ∑ f : plan tag (E:=E) d, bit (∀ i, A i.1 (f.val i)) := by
  rw [sum_bit,← Fintype.card_subtype]
  change _ = (Fintype.card (hitPlan tag A d):ℝ)
  rw [Fintype.card_congr (plans tag A d H)]
  simp only [selection,Fintype.card_pi,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_subtype,Nat.cast_prod,tally]

theorem mixed_count {Ω : Type} [Fintype Ω] (P : Law Ω) (B : Ω → κ → E → Prop)
    (H : ∀ x, Distinct tag (B x)) :
    (P.E fun x => ∏ j, ((tally (B x) j).descFactorial (d j) : ℝ)) =
      ∑ f : plan tag (E:=E) d, P.pr (fun x => ∀ i, B x i.1 (f.val i)) := by
  simp only [Law.pr,← Law.sum]
  exact P.cong (fun x => count tag (B x) d (H x))

end ProductBr.Falling
