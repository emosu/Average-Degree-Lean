import V6.FailLargeRough
import V6.FailLargeMass
import V6.FailLargeChoose
import V6.Parameters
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
open Graph Graph.Chain FailCover FailOmit
set_option maxHeartbeats 2800000
variable {β u ε : ℝ} {L : V → ℝ} {marks : Bool}
open Batch
namespace Large
variable (B : Large G P x y e A n marks) {K : ℝ}

variable {δ : ℝ}

def Sound (D k : ℕ) (δ : ℝ) :=
  80 ≤ levels D k ∧
  ∀ {V : Type} [Fintype V] {G : Graph V} {P : Color V D} {x y : V}
    {e : Fin D} {A : Finset (Fin D)} {n : ℕ} {marks : Bool}
    (B : Large G P x y e A n marks), G.Critical D → Frame G P x y → A.card = k →
    40 ≤ n → Drop P x y e A n (levels D k) →
    ∀ (L : V → ℝ) (u β : ℝ), (∀ t, 0 ≤ L t) → (∀ t, L t ≤ reference G D t) →
    L x ≤ u*D → 0 ≤ β → β ≤ 1 →
    let s := (G.deg x:ℝ)/D
    B.pay L β ≤ s*affine s B.meanZ + s*u*B.meanZ +
      max β (1/4)*(B.meanZ-(G.p D x:ℝ)/D) + δ

theorem eventual_walk (dp : 0 < δ) :
    ∃ N : ℕ, ∀ D k : ℕ, N ≤ D → N ≤ k → Sound D k δ := by
  obtain ⟨ε,ep,N,H⟩ := eventually_capped dp
  refine ⟨N,?_⟩
  intro D k hd hk
  obtain ⟨d,k₀,ke,h,a,c,r,p⟩ := H D k hd hk
  refine ⟨h,?_⟩
  intro V inst G P x y e A n marks B crit frame eq ll drop L u β lp cap lb bp bu s
  subst k
  obtain ⟨m,w⟩ := B.absorption crit frame d (by omega) (l:=levels D A.card) (by omega)
    drop a c r
  have mass := B.mass_full crit frame d k₀ ke (l:=levels D A.card) (by omega) ll ep drop
    lp cap ((B.mass_mono cap).trans m) w
  have pay := B.walk_mean crit frame d (by omega) lp cap lb bp bu w
  dsimp only at mass
  unfold s
  linarith only [mass,pay,p]

def target (s q β : ℝ) :=
  s*(1+(Weights.u s+1+Weights.c s)*(1-q)) + max β (1/4)*(s-q)

def failurePay (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (A : Finset (Fin D)) (n : ℕ) (L : V → ℝ) (β : ℝ) :=
  mean (fun Q : Space P x y => ∑ z ∈ Q.val.failures x y e false A A (n+1),
    (T2 G D L z + price β (G.p D z))) / D

theorem failure_bound (crit : G.Critical D) (frame : Frame G P x y) (he : P.miss y e)
    (h : Sound D (P.missing x).card δ)
    (ll : 40 ≤ n) (drop : Drop P x y e (P.missing x) n (levels D (P.missing x).card))
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ reference G D t)
    (lb : L x ≤ (2/3)*(D:ℝ)) (bp : 0 ≤ β) (bu : β ≤ 1) :
    failurePay G P x y e (P.missing x) n L β ≤
      target ((G.deg x:ℝ)/D) (dest P x y e (P.missing x) n) β + δ := by
  obtain ⟨B⟩ := make frame he n false
  have d : 0 < (D:ℝ) := Nat.cast_pos.mpr ((crit.deg_pos x).trans_le (crit.cap x))
  have eq : (G.p D x:ℝ)/D = 1 - (G.deg x:ℝ)/D := by
    rw [Graph.p,Nat.cast_sub (crit.cap x),sub_div,div_self d.ne']
  have low : L x ≤ Weights.u ((G.deg x:ℝ)/D)*D := by
    rw [← div_le_iff₀ d,Weights.u,← eq]
    exact le_min (div_le_div_of_nonneg_right ((cap x).trans (ref_le _ _ _)) d.le)
      ((div_le_iff₀ d).mpr lb)
  have t := h.2 B crit frame rfl ll drop L _ _ lp cap low bp bu
  dsimp only at t
  rw [eq,B.meanZ_eq] at t
  unfold pay at t
  simp only [B.SZ_eq,Bool.false_eq_true,if_false] at t
  refine t.trans_eq ?_
  unfold target affine
  ring

end Large

end
end V6.FailWalk