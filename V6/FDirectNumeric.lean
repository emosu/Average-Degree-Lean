import V6.FDirect
import V6.Lemma41

/-! Averaging the table over the failure set and over the coloring.
The same normalization works for the surcharge due to the forbidden
choices. The case of an empty outside palette needs no cancellation. -/
namespace V6.DCount.Direct
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
    {x y : V} {e : Fin D} {d₀ b₀ : ℝ}

theorem normalize (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (S : Space P x y → Finset V) (hd : 0 < d₀)
    (size : Loss.mean (fun Q => ((S Q).card:ℝ)) = b₀*d₀*D)
    (w : Space P x y → V → ℝ) (a b : ℝ)
    (bound : ∀ Q, ∀ z ∈ S Q, w Q z ≤ a*(P.missing x).card*((P.outside x e).card:ℝ) +
      b*((P.outside x e).card:ℝ)*((P.outside x e).card-1)) :
    let s := (G.deg x:ℝ)/D
    let u := 1/(D:ℝ)
    Loss.mean (fun Q => ∑ z ∈ S Q, w Q z)/(d₀*(D:ℝ)^3) ≤
      (s-2*u)*b₀*(a*((P.missing x).card*u)+b*(s-3*u)) := by
  dsimp only
  obtain ⟨_,deg,out⟩ := base_sizes h f he
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by have := h.cap x; omega)
  let W := a*(P.missing x).card*((P.outside x e).card:ℝ) +
      b*((P.outside x e).card:ℝ)*((P.outside x e).card-1)
  have st : Loss.mean (fun Q => ∑ z ∈ S Q, w Q z) ≤
      Loss.mean (fun Q => ((S Q).card:ℝ))*W := by
    unfold Loss.mean
    rw [div_mul_eq_mul_div, sum_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun Q _ => ?_
    have step : (∑ z ∈ S Q, w Q z) ≤ ∑ _z ∈ S Q, W := sum_le_sum (bound Q)
    rwa [sum_const,nsmul_eq_mul] at step
  refine (div_le_div_of_nonneg_right st (by positivity : 0 ≤ d₀*(D:ℝ)^3)).trans ?_
  rw [size]
  unfold W
  rw [out,Nat.cast_sub deg,Nat.cast_ofNat]
  apply le_of_eq
  field_simp
  ring

theorem direct_mean (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (S : Space P x y → Finset V) (hd : 0 < d₀)
    (size : Loss.mean (fun Q => ((S Q).card:ℝ)) = b₀*d₀*D)
    (A : Space P x y → V → Finset (Fin D))
    (sub : ∀ Q, ∀ z ∈ S Q, A Q z ⊆ P.missing x)
    (ha : ∀ Q, ∀ z ∈ S Q, 2 ≤ (A Q z).card) :
    let s := (G.deg x:ℝ)/D
    let u := 1/(D:ℝ)
    Loss.mean (fun Q => ∑ z ∈ S Q, cost Q.val x (A Q z) (P.outside x e))/(d₀*(D:ℝ)^3) ≤
      (s-2*u)*b₀*(2*((P.missing x).card*u)+3*(s-3*u)) := by
  apply normalize h f he S hd size (fun Q z => cost Q.val x (A Q z) (P.outside x e)) 2 3
  intro Q z hz
  have su : A Q z ⊆ Q.val.missing x := by rw [space_A]; exact sub Q z hz
  simpa only [space_A,space_O] using direct_actual su (ha Q z hz) e

end
end V6.DCount.Direct
