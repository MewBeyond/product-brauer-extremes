import ProductBr.Omission

noncomputable section
open Finset Real
namespace ProductBr.Window

/-- Parameters shared by the two experiments. The cutoff parameter u
is integral. R and Y are logarithms. -/
def scale (C : ℝ) := 200*(1+C)
def top (Q : ℕ) (C : ℝ) := log Q / scale C
def length (Q : ℕ) (C : ℝ) (u : ℕ) := top Q C / u
def omitTo (F : ℕ) (C : ℝ) := max F ⌈max (exp 1) (2*C)⌉₊

structure Valid (Q F : ℕ) (C : ℝ) (u : ℕ) : Prop where
  hc : 1 ≤ C
  hu : (4:ℝ) ≤ u
  cut : exp (2*(4*C))*(4*C)^2 ≤ √(u:ℝ)
  nonempty : 1 ≤ length Q C u
  large : (F : ℝ) ≤ exp (top Q C)

def interval (Q F : ℕ) (C : ℝ) (u : ℕ) :=
  (⌊exp (length Q C u)⌋₊+1).primesBelow.filter fun p => omitTo F C < p

abbrev Index (Q F : ℕ) (C : ℝ) (u : ℕ) := ↥(interval Q F C u)

variable {Q F u : ℕ} {C : ℝ}

lemma mem (p : ℕ) :
    p ∈ interval Q F C u ↔ p.Prime ∧ omitTo F C < p ∧ log p ≤ length Q C u := by
  rw [interval,mem_filter,Nat.mem_primesBelow,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hl,hp⟩,hf⟩
    exact ⟨hp,hf,(log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ)<p)).mpr
      ((Nat.cast_le.mpr hl).trans (Nat.floor_le (exp_pos _).le))⟩
  rintro ⟨hp,hf,ht⟩
  exact ⟨⟨Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast hp.pos : (0:ℝ)<p)).mp ht),
    hp⟩,hf⟩

def primes (Q F : ℕ) (C : ℝ) (u : ℕ) : PrimeList (Index Q F C u) where
  p := Subtype.val
  prime i := ((mem _).mp i.property).1
  inj := Subtype.val_injective

lemma covers (Q F : ℕ) (C : ℝ) (u : ℕ) :
    (primes Q F C u).Covers (omitTo F C) (length Q C u) :=
  fun p hp hf ht => ⟨⟨p,(mem _).mpr ⟨hp,hf,ht⟩⟩,rfl⟩

lemma upper (i : Index Q F C u) : (primes Q F C u).cost i ≤ length Q C u :=
  ((mem _).mp i.property).2.2

lemma lower (i : Index Q F C u) :
    F < (primes Q F C u).p i ∧ 1 ≤ (primes Q F C u).cost i ∧
      2*C ≤ (primes Q F C u).norm i := by
  have ht := ((mem _).mp i.property).2.1
  rw [omitTo,max_lt_iff] at ht
  have hl := max_le_iff.mp (Nat.ceil_le.mp ht.2.le)
  exact ⟨ht.1,(le_log_iff_exp_le ((exp_pos _).trans_le hl.1)).mpr hl.1,hl.2⟩

variable (h : Valid Q F C u)
include h

lemma Valid.product : u * length Q C u = top Q C := by
  have hu : (0:ℝ) < u := by linarith [h.hu]
  rw [length,mul_div_cancel₀ _ hu.ne']

lemma Valid.width : length Q C u ≤ top Q C := by
  exact (le_mul_of_one_le_left (zero_le_one.trans h.nonempty) (by linarith [h.hu] : (1:ℝ) ≤ u)).trans_eq
    h.product

lemma Valid.ht : 1 ≤ top Q C := h.nonempty.trans h.width
lemma Valid.pos : 0 < length Q C u := zero_lt_one.trans_le h.nonempty
lemma Valid.sc : 0 < scale C := by unfold scale; linarith [h.hc]

lemma Valid.cost :
    log Q / length Q C u = scale C * u := by
  rw [div_eq_iff h.pos.ne',mul_assoc,h.product,top,mul_div_cancel₀ _ h.sc.ne']

end ProductBr.Window
