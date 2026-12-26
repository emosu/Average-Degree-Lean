import V6.RetainPostCost
import V6.FDirectEscapeBound
import V6.FDirectNumeric
import V6.FSavingNet
import V6.InitialSaving

/-! Section 5. Averages on the original finite space and common terms
of the two estimates for N*. -/
namespace V6.DCount.Post
open Color Graph Graph.Chain Finset Dispatch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {D n k j : ℕ} {G : Graph V} {P : Color V D}
  {x y z t : V} {e : Fin D} {d₀ b₀ : ℝ}
  {S : Space P x y → Finset V} {W : Space P x y → V → Finset (Fin D)}
  {a : Space P x y → V → Fin D}

section
variable {X : Type*} [Fintype X]

theorem avg_mono {f g : X → ℝ} (h : ∀ v, f v ≤ g v) : Loss.mean f ≤ Loss.mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun v _ => h v) (Nat.cast_nonneg _)

theorem avg_const [Nonempty X] (c : ℝ) : Loss.mean (fun _ : X => c) = c := by
  have p : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [Loss.mean,sum_const,card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ p.ne']

theorem avg_add (f g : X → ℝ) :
    Loss.mean (fun v => f v + g v) = Loss.mean f + Loss.mean g := by
  simp only [Loss.mean,sum_add_distrib,add_div]

theorem avg_sub (f g : X → ℝ) :
    Loss.mean (fun v => f v - g v) = Loss.mean f - Loss.mean g := by
  simp only [Loss.mean,sum_sub_distrib,sub_div]

theorem avg_mul (c : ℝ) (f : X → ℝ) :
    Loss.mean (fun v => c * f v) = c * Loss.mean f := by
  simp only [Loss.mean,← mul_sum,mul_div_assoc]

theorem avg_div (f : X → ℝ) (c : ℝ) :
    Loss.mean (fun v => f v / c) = Loss.mean f / c := by
  simp only [Loss.mean,← sum_div]
  ring

end

def avgB (P : Color V D) (x y : V) (e : Fin D) (k : ℕ) :=
  Loss.mean (fun Q : Space P x y => Saving.B Q.val x e k)

def avgR (P : Color V D) (x y : V) (e : Fin D) (S : Space P x y → Finset V) (n : ℕ) :=
  Loss.mean (fun Q => ((Saving.R Q.val x e (S Q) n).card:ℝ)) / D

def count (P : Color V D) (x y : V) (e : Fin D) (W : V → Finset (Fin D))
    (a : V → Fin D) (S : Finset V) :=
  ∑ z ∈ S, ((Initial.triples P x y z (W z) (a z) e).card:ℝ)

def fee (P : Color V D) (x : V) (e : Fin D) (n : ℕ) :=
  Escape.F1 n * (P.missing x).card * ((P.outside x e).card:ℝ) +
    Escape.F2 n * ((P.outside x e).card:ℝ) * ((P.outside x e).card-1)

def later (P : Color V D) (x : V) (e : Fin D) (W : V → Finset (Fin D))
    (a : V → Fin D) (S : Finset V) :=
  ∑ z ∈ S, lateCost P x z e (choices P x (W z) (a z) e) (P.outside x e)

def earlier (P : Color V D) (x : V) (e : Fin D) (W : V → Finset (Fin D))
    (a : V → Fin D) (S : Finset V) :=
  ∑ z ∈ S, Direct.cost P x (choices P x (W z) (a z) e) (P.outside x e)

theorem avgB_nonneg (hk : 11 ≤ k) : 0 ≤ avgB P x y e k := by
  unfold avgB Loss.mean Saving.B
  exact div_nonneg (sum_nonneg fun _ _ => div_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Saving.pair_nonneg hk _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem avgR_le (hk : 11 ≤ k) (hn : 11 ≤ n) :
    avgR P x y e S n ≤ Saving.omega k n * avgB P x y e k := by
  unfold avgR avgB
  rw [← avg_div,← avg_mul]
  exact avg_mono (fun Q => Saving.B_ge hk hn Q.val x e (S Q))

theorem avg_residual (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hD : 36 ≤ D) (hk : (P.missing x).card = k) :
    Loss.mean (fun Q : Space P x y => ((P.outside x e).card:ℝ) -
        D * Saving.B Q.val x e (P.missing x).card) =
      D * ((G.deg x:ℝ)/D - 2*(1/(D:ℝ)) - avgB P x y e k) := by
  obtain ⟨_,dg,out⟩ := base_sizes h f he
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  rw [avg_sub,avg_const,avg_mul,hk,out,Nat.cast_sub dg,Nat.cast_ofNat]
  unfold avgB
  field_simp

theorem later_drop (e : Fin D) (S : Space P x y → Finset V)
    (W : Space P x y → V → Finset (Fin D)) (a : Space P x y → V → Fin D)
    (hk : (P.missing x).card = k) (hj : j = 1 ∨ j = 2) (eq : k = n+j) (hn : 11 ≤ n)
    (ha : ∀ Q, ∀ z ∈ S Q, n ≤ (choices Q.val x (W Q z) (a Q z) e).card) :
    Loss.mean (fun Q => later Q.val x e (W Q) (a Q) (S Q)) ≤
      Saving.omega' k n * Loss.mean (fun Q : Space P x y =>
        fullCost (P.missing x) (P.outside x e) (openCost Q.val x e)) := by
  rw [← avg_mul]
  refine avg_mono fun Q => ?_
  have kq : (Q.val.missing x).card = k := by rw [space_A,hk]
  have b := drop_cost Q.val x e (S Q) (fun z => choices Q.val x (W Q z) (a Q z) e)
    (fun _ _ => sdiff_subset) (ha Q) kq hn (by omega) (by omega)
  rw [space_A,space_O] at b
  simpa only [later,Saving.omega',space_O] using b

end
end V6.DCount.Post