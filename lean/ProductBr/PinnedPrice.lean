import ProductBr.LogColumns

noncomputable section
open Real Finset Filter Topology ProductBr.Fast ProductBr.Window
namespace ProductBr.Study

variable {d F : ℕ} (S : Study d F) {C : ℝ} {u h : ℕ}
  (c : Label) (e : S.E) (v : S.V) (y : S.Ω v)

def edgeTest (b : Bool) (z : ℝ) (x : S.sample) : Prop := z < sign b * S.W c e x

def pinned (b : Bool) (z : ℝ) : ℝ :=
  S.P.pr fun x => S.edgeTest c e b z (Function.update x v y)

def middle (C : ℝ) (u : ℕ) := S.central (S.sieveList C u) (S.usable C u) c e v

lemma squares_bound (hv : v ∈ S.graph.ends e) :
    Tilt.squares (S.coin c e v y C u) ≤ 32 * (d:ℝ)^2 := by
  let L := S.sieveList C u
  calc
    _ ≤ ∑ i, (4*(d:ℝ))^2 * (L.norm i)⁻¹^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_pow,← div_eq_mul_inv]
      exact pow_le_pow_left₀ (Tilt.chance_unit _).1 (S.coin_rate c e v y hv i) _
    _ = (4*(d:ℝ))^2 * ∑ i, (L.norm i)⁻¹^2 := (mul_sum _ _ _).symm
    _ ≤ (4*(d:ℝ))^2 * 2 := mul_le_mul_of_nonneg_left (L.squares univ) (by positivity)
    _ = _ := by ring

theorem fixed_limits (hv : v ∈ S.graph.ends e) (hw : Valid S.Q F C u)
    (geo : S.Level h C) (hn : 2 ≤ h) (hk : 4*(d:ℝ) ≤ C) (b : Bool) (z : ℝ) :
    Tilt.coinTail (S.coin c e v y C u) b (z + loss d F C u) -
        (zeroPrice S.Q d C + price S.Q C u) ≤ S.pinned c e v y b z ∧
    S.pinned c e v y b z ≤ Tilt.coinTail (S.coin c e v y C u) b (z - loss d F C u) +
        (zeroPrice S.Q d C + price S.Q C u) := by
  have hh := S.coupled_center c e v y hv hw geo hn hk
  have h₁ := hh.lower (fun _ => b) (fun _ => z)
  have h₂ := hh.upper (fun _ => b) (fun _ => z)
  simp only [exceed,forall_const] at h₁ h₂
  exact ⟨h₁,h₂⟩

lemma middle_bound (hw : Valid S.Q F C u) :
    |S.middle c e v C u - density c * log (length S.Q C u)| ≤ 40*(d:ℝ)^2 + omitTo F C + 12 :=
  S.center_sum (S.sieveList C u) (S.usable C u) c e v hw.nonempty upper (covers _ _ _ _)

theorem mean_square (hv : v ∈ S.graph.ends e) (hw : Valid S.Q F C u)
    (geo : S.Level h C) (hn : 1 ≤ h) :
    ((S.U v).E fun x => (Tilt.expected (S.coin c e v x C u) - S.middle c e v C u)^2)
      ≤ 32*(d:ℝ)^2 + residual S.Q C :=
  (S.center_squared (S.sieveList C u) (S.usable C u) c e v geo hn (zero_le_one.trans hw.hc)
    (zero_le_one.trans hw.nonempty) upper hv).trans
      (add_le_add_left (S.center_error hw) _)

end ProductBr.Study
