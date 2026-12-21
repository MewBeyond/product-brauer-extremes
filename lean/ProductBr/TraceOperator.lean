import ProductBr.FrameHits

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V L : Type} [Field K] [AddCommGroup V] [Module K V] [Field L] [Algebra K L]
  {μ : K} {J : Form K V} {a : L}

def T (F : Sim J μ) (x : V) : V := F.e x + μ • F.e.symm x

def linearHit (F : Sim J μ) (t : K) := ∃ x : V, x ≠ 0 ∧ T F x = t • x

lemma zero_T (F : Sim J μ) : T F 0 = 0 := by simp [T]

lemma complementary (F : Sim J μ) (x y : V) :
    J.B (F.e x) y = μ * J.B x (F.e.symm y) := by
  simpa using F.sim x (F.e.symm y)

lemma symmetric_T (F : Sim J μ) (x y : V) :
    J.B (T F x) y = J.B x (T F y) := by
  unfold T
  rw [J.add,J.addR,J.smul,J.smulR,complementary F x y,
    J.skew x (F.e y),complementary F y x,J.skew y (F.e.symm x)]
  ring

lemma perpendicular (F : Sim J μ) {x y : V} {t u : K} (htu : t ≠ u)
    (hx : T F x = t • x) (hy : T F y = u • y) : J.B x y = 0 := by
  have h := symmetric_T F x y
  rw [hx,hy,J.smul,J.smulR] at h
  exact (mul_eq_zero.mp (show (t-u)*J.B x y = 0 by
    rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr htu)

lemma frame_T (F : Sim J μ) (w : Frame J μ a)
    (h : ∀ x, F.e (w.w x) = w.w (a*x)) (ha : a ≠ 0) (x : L) :
    T F (w.w x) = w.w (rootTrace μ a * x) := by
  have h' : F.e.symm (w.w x) = w.w (x/a) := by
    apply F.e.injective
    rw [LinearEquiv.apply_symm_apply,h,mul_div_cancel₀ x ha]
  rw [T,h,h',rootTrace,add_mul,map_add,
    show algebraMap K L μ / a * x = μ • (x/a) by rw [Algebra.smul_def]; ring,map_smul]

lemma frame_eigen {t : K} (F : Sim J μ) (w : Frame J μ a)
    (h : ∀ x, F.e (w.w x) = w.w (a*x))
    (ha : a ≠ 0) (ht : rootTrace μ a = algebraMap K L t) (x : L) :
    T F (w.w x) = t • w.w x := by
  rw [frame_T _ _ h ha,ht,← Algebra.smul_def,map_smul]

lemma root_linear {F : Sim J μ} {t : K} (h : Root F a)
    (ha : a ≠ 0) (ht : rootTrace μ a = algebraMap K L t) :
    linearHit F t := by
  obtain ⟨f,hf⟩ := root_frame h
  exact ⟨f.w 1,fun he => one_ne_zero (f.emb (he.trans (map_zero _).symm)),
    frame_eigen F f hf ha ht 1⟩

lemma linear_recurrence (F : Sim J μ) (t : K) (x : V) :
    T F x = t • x ↔ F.e (F.e x) = t • F.e x - μ • x := by
  rw [← F.e.injective.eq_iff,T,map_add,map_smul,LinearEquiv.apply_symm_apply,
    map_smul,eq_sub_iff_add_eq]

lemma compatible_twist (F : Sim J μ) (h : Sim J 1) (x : V) :
    T (twist F h) (h.e x) = h.e (T F x) := by simp [T,twist]

lemma linear_twist {F : Sim J μ} {t : K} (h : linearHit F t) (g : Sim J 1) :
    linearHit (twist F g) t := by
  obtain ⟨x,hx,he⟩ := h
  exact ⟨g.e x,by simpa using hx,by rw [compatible_twist,he,map_smul]⟩

end ProductBr.Form
