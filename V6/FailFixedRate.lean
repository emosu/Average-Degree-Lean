import V6.FailFixedAverage
import V6.FailOmitPre
import V6.FailOmitLimit
import V6.FailOmitReserveLimit
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}
open DCount Persist
variable {e : Fin D} {l n : ℕ}
  {F : Space P x y → Fin D → V → Finset (V × V)}
  {wit : Space P x y → V → Finset (Fin D)}
  {α : ℝ}

def fixedZ (P : Color V D) (x y : V) (e : Fin D) (A I : Finset (Fin D)) (n : ℕ) :=
  P.failures x y e true A I (n+1)

def μ (P : Color V D) (x y : V) (e : Fin D) (A I : Finset (Fin D)) (n : ℕ) :=
  mean (fun q : Space P x y => prev q.val x y e A I (n+1) / D)

def forced (P : Color V D) (x y : V) (e : Fin D) (A I : Finset (Fin D)) (n : ℕ)
    (wit : Space P x y → V → Finset (Fin D)) :=
  mean (fun q : Space P x y =>
    ((q.val.forcedSet true A (fixedZ q.val x y e A I n) (wit q)).card:ℝ) / D)

def priceError (D k : ℕ) := (k:ℝ)*(Real.log D + 13*Real.sqrt D)/D

omit [Fintype V] in
theorem unit_rate (hd : 0 < D) (S : Finset V) (cap : S.card ≤ D) :
    (S.card:ℝ)/D ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr hd)).mpr (Nat.cast_le.mpr cap)

theorem μ_le (P : Color V D) (x y : V) (e : Fin D) (A I : Finset (Fin D)) (n : ℕ)
    (hd : 0 < D) : μ P x y e A I n ≤ 1 :=
  mean_le_const fun _ => unit_rate hd _ (failure_cap _ _ _ _ _ _ _ _)

theorem forced_le (P : Color V D) (x y : V) (e : Fin D) (A I : Finset (Fin D)) (n : ℕ)
    (wit : Space P x y → V → Finset (Fin D)) (hd : 0 < D) : forced P x y e A I n wit ≤ 1 := by
  refine mean_le_const fun _ => (div_le_one (Nat.cast_pos.mpr hd)).mpr ?_
  exact Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin D).le)

theorem price_mass (blank : P.Blank x y) (hd : 2 ≤ D)
    (good : (∑ v ∈ P.allNbr x y y, ((D - P.deg x y v : ℕ) : ℝ)) ≤ (D:ℝ)*Real.log D)
    (ha : A = P.missing x) (hm : 11 ≤ I.card)
    (fw : ∀ q : Space P x y, Fails q.val x y e true A I (fixedZ q.val x y e A I n) (wit q))
    (frame : Graph.Chain.Frame G P x y) :
    mean (fun q : Space P x y => (∑ z ∈ fixedZ q.val x y e A I n, (G.p D z:ℝ))/D) ≤
      forced P x y e A I n wit + priceError D A.card := by
  subst A
  have u := fixed_bound blank hd good (fun p => (p:ℝ)) (fun _ => le_rfl)
    (fun _ => I) (fun q => fixedZ q.val x y e (P.missing x) I n) wit (fun _ => (by omega : 0 < I.card)) fw
  have v := div_le_div_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) D)
  unfold forced priceError
  simp only [frame.deg,add_div] at v
  rw [mean_div,mean_div]
  exact v

end
end V6.FailWalk