import ProductBr.Symplectic

noncomputable section
open Finset
namespace ProductBr.Form

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (J : Form K V)

def shear (u : V) (a : K) : V →ₗ[K] V where
  toFun x := x + (a * J.B u x) • u
  map_add' x y := by simp only [J.addR,mul_add,add_smul]; abel
  map_smul' k x := by simp only [J.smulR,smul_add,smul_smul,RingHom.id_apply,mul_left_comm]

lemma shear_apply (u x : V) (a : K) : J.shear u a x = x + (a*J.B u x) • u := rfl

lemma shear_coherence (u : V) (a : K) (x : V) : J.shear u a (J.shear u (-a) x) = x := by
  rw [shear_apply,shear_apply,J.addR,J.smulR,J.alt,mul_zero,add_zero,neg_mul,neg_smul]
  abel

def transvection (u : V) (a : K) : J.Sim 1 where
  e := LinearEquiv.ofLinear (J.shear u a) (J.shear u (-a))
    (LinearMap.ext (J.shear_coherence u a))
    (LinearMap.ext (fun x => by simpa using J.shear_coherence u (-a) x))
  sim x y := by
    change J.B (J.shear u a x) (J.shear u a y) = _
    rw [shear_apply,shear_apply,J.add,J.addR,J.addR,J.smulR,J.smulR,J.smul,J.smul,J.alt,
      J.skew x u]
    ring

end ProductBr.Form
