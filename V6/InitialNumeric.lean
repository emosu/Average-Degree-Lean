import V6.Lemma41
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The per-vertex allowance Aⱼ of Section 5, with the row,
return and special-edge costs normalized by Δ². -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {e : Fin D} {F : Finset (Fin D)} {α β : ℝ}

def A (D d k j : ℕ) (α : ℝ) : ℝ :=
  let u := 1 / (D:ℝ)
  let s := (d:ℝ) / D
  let r := s - 2 * u
  (α - 11*u)*(1+r) + s*(min (1-s) (2/3) - 11*u) + α*u +
    2*(k:ℝ)/((k:ℝ)-j-6)*s*u

private theorem identity_cost {D : ℝ} (hD : 0 < D) (T d l p b c k w α : ℝ) :
    (T / D^2 +
       ((α-11*(1/D))*(1+(d/D-2*(1/D))) + d/D*(l-11*(1/D)) +
          α*(1/D) + 2*k*w*(d/D)*(1/D)) +
       p/D + b*(α-11*(1/D)) + c/4)*D^2 =
    T + (D+1+(d-2))*(α*D-11) + d*(l*D-11) + D*p + D*(b*(α*D-11)) +
      c*(D^2/4) + 2*k*(d/D)*D*w + 11 := by
  field_simp
  ring

private theorem normalize_real {D d l m p b c k j α R T : ℝ}
    (hd : 12 ≤ D) (dd : 0 ≤ d) (cc : 0 ≤ c)
    (hl : l ≤ m*D-11)
    (raw : R ≤ T + (D+1+(d-2))*(α*D-11) + d*l + D*p + D*(b*(α*D-11)) +
      c*((D-12)^2/4) + 2*k*(d/D)*D/(k-j-6)) :
    R / D^2 ≤ T / D^2 +
       ((α-11*(1/D))*(1+(d/D-2*(1/D))) + d/D*(m-11*(1/D)) +
          α*(1/D) + 2*k/(k-j-6)*(d/D)*(1/D)) +
       p/D + b*(α-11*(1/D)) + c/4 := by
  have hD : 0 < D := by linarith
  apply (div_le_iff₀ (pow_pos hD 2)).mpr
  rw [div_eq_mul_inv (2*k) (k-j-6),identity_cost hD]
  have sq : (D-12)^2/4 ≤ D^2/4 := by linarith
  rw [div_eq_mul_inv _ (k-j-6)] at raw
  linarith only [raw,mul_le_mul_of_nonneg_left hl dd,mul_le_mul_of_nonneg_left sq cc]

theorem normalize (h : G.Critical D) (hd : 12 ≤ D) (f : Frame G P x y) (he : P.miss y e)
    {R T l : ℝ} (hl : l ≤ min (1 - (G.deg x:ℝ)/D) (2/3)*D - 11)
    (raw : R ≤ T + ((D:ℝ) + 1 + (P.outside x e).card)*(α*D-11) +
      (G.deg x:ℝ)*l + D*(G.p D z:ℝ) + (D:ℝ)*(F.card*(α*D-11)) +
      ((F \ P.missing z).card:ℝ)*(((D:ℝ)-12)^2/4) +
      2*((P.missing x).card:ℝ)*((G.deg x:ℝ)/D)*D/(((P.missing x).card:ℝ)-j-6)) :
    R / (D:ℝ)^2 ≤ T / (D:ℝ)^2 + A D (G.deg x) (P.missing x).card j α +
      (G.p D z:ℝ)/D + F.card*(α-11*(1/(D:ℝ))) + ((F \ P.missing z).card:ℝ)/4 := by
  obtain ⟨_,d2,o⟩ := base_sizes h f he
  rw [o,Nat.cast_sub d2,Nat.cast_ofNat] at raw
  exact normalize_real (by exact_mod_cast hd : (12:ℝ) ≤ D)
    (Nat.cast_nonneg (G.deg x)) (Nat.cast_nonneg _) hl raw

end
end V6.DCount.Initial
