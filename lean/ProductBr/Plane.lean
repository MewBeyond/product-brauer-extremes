import ProductBr.TraceOperator

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {μ : K}

def plane (K : Type) [Field K] : Form K (K × K) where
  B x y := x.1*y.2 - x.2*y.1
  add x y z := by simp only [Prod.fst_add,Prod.snd_add]; ring
  smul c x y := by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  skew x y := by ring
  alt x := by ring
  perfect x h := by
    apply Prod.ext
    · simpa using h (0,1)
    · simpa using h (1,0)

def plusPlane (J : Form K V) : Form K ((K × K) × V) where
  B x y := (plane K).B x.1 y.1 + J.B x.2 y.2
  add x y z := by simp only [Prod.fst_add,Prod.snd_add,Form.add]; ring
  smul c x y := by simp only [Prod.smul_fst,Prod.smul_snd,Form.smul]; ring
  skew x y := by rw [(plane K).skew x.1,J.skew x.2]; ring
  alt x := by rw [Form.alt,Form.alt,add_zero]
  perfect x h := by
    apply Prod.ext
    · exact (plane K).perfect _ (fun y => by simpa using h (y,0))
    · exact J.perfect _ (fun y => by simpa using h (0,y))

namespace Plane
abbrev Row (K : Type) := K × K × K × K

def mat (r : Row K) : (K × K) →ₗ[K] (K × K) where
  toFun x := (r.2.1*x.1+r.2.2.1*x.2,r.2.2.2*x.1+(r.1-r.2.1)*x.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' a x := by ext <;> simp <;> ring

def valid (μ : K) (r : Row K) := r.2.2.1*r.2.2.2 = r.2.1*(r.1-r.2.1)-μ

def row (F : Sim (plane K) μ) : Row K :=
  ((F.e (1,0)).1 + (F.e (0,1)).2,(F.e (1,0)).1,(F.e (0,1)).1,(F.e (1,0)).2)

def tr (F : Sim (plane K) μ) := (row F).1

lemma row_ok (F : Sim (plane K) μ) : valid μ (row F) := by
  have h := F.sim (1,0) (0,1)
  simp [plane] at h
  simp [row,valid]
  linear_combination -h

lemma recover (F : Sim (plane K) μ) (x : K × K) : mat (row F) x = F.e x := by
  have h : x = x.1 • ((1:K), (0:K)) + x.2 • ((0:K),(1:K)) := by ext <;> simp
  conv => rhs; rw [h,map_add,map_smul,map_smul]
  ext <;> simp [row,mat] <;> ring

lemma generates {r : Row K} (h : valid μ r) (x y : K × K) :
    (plane K).B (mat r x) (mat r y) = μ * (plane K).B x y := by
  have e : μ = r.2.1*(r.1-r.2.1)-r.2.2.1*r.2.2.2 := by
    unfold valid at h; linear_combination h
  rw [e]
  simp only [mat,plane,LinearMap.coe_mk,AddHom.coe_mk]
  ring

lemma recurrence {r : Row K} (h : valid μ r) (x : K × K) :
    mat r (mat r x) = r.1 • mat r x - μ • x := by
  have e : μ = r.2.1*(r.1-r.2.1)-r.2.2.1*r.2.2.2 := by
    unfold valid at h; linear_combination h
  rw [e]
  ext <;> simp [mat] <;> ring

lemma T_eq (F : Sim (plane K) μ) (x : K × K) : T F x = tr F • x := by
  rw [linear_recurrence, tr]
  simpa only [recover] using recurrence (row_ok F) x

end Plane

end ProductBr.Form
