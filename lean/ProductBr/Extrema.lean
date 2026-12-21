import ProductBr.Abundance

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F) (c : Label) (b : Bool) (x : S.sample)

open scoped Classical in
def peak : ℝ :=
  if h : (univ : Finset S.E).Nonempty then univ.sup' h (fun e => sign b * S.W c e x) else 0

def maximum := S.peak c true x
def minimum := -S.peak c false x

lemma nonempty (h : 0 < S.M) : (univ : Finset S.E).Nonempty := by
  rw [← card_pos,card_univ]
  exact_mod_cast (show (0:ℝ) < Fintype.card S.E from h)

lemma peak_spec (h : 0 < S.M) : ∃ e, S.peak c b x = sign b * S.W c e x := by
  rw [peak,dif_pos (S.nonempty h)]
  obtain ⟨e,_,he⟩ := Finset.exists_mem_eq_sup' (S.nonempty h) (fun e => sign b * S.W c e x)
  exact ⟨e,he⟩

lemma peak_bound (e : S.E) : sign b * S.W c e x ≤ S.peak c b x := by
  rw [peak,dif_pos (show (univ : Finset S.E).Nonempty from ⟨e,mem_univ _⟩)]
  exact le_sup' (fun j => sign b * S.W c j x) (mem_univ e)

lemma extremes (h : 0 < S.M) :
    (∃ e, S.maximum c x = S.W c e x) ∧ (∃ e, S.minimum c x = S.W c e x) := by
  obtain ⟨i,hi⟩ := S.peak_spec c true x h
  obtain ⟨j,hj⟩ := S.peak_spec c false x h
  exact ⟨⟨i,by simpa [maximum,sign] using hi⟩,⟨j,by simp [minimum,hj,sign]⟩⟩

lemma extrema_bounds (e : S.E) : S.minimum c x ≤ S.W c e x ∧ S.W c e x ≤ S.maximum c x := by
  constructor
  · rw [minimum,neg_le]
    simpa [sign] using S.peak_bound c false x e
  simpa [sign,maximum] using S.peak_bound c true x e

lemma minimum_nn (h : 0 < S.M) : 0 ≤ S.minimum c x := by
  obtain ⟨e,he⟩ := (S.extremes c x h).2
  exact he.symm ▸ S.W_nonnegative c e x

lemma peak_hit (h : 0 < S.M) (z : ℝ) :
    0 < S.hits c b z x ↔ z < S.peak c b x := by
  rw [S.hits_pos]
  constructor
  · rintro ⟨e,he⟩; exact he.trans_le (S.peak_bound c b x e)
  obtain ⟨e,he⟩ := S.peak_spec c b x h
  exact fun hz => ⟨e,hz.trans_eq he⟩

end ProductBr.Study
