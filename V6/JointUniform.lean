import V6.JointEvent
import V6.JointRange
import V6.JointScalar
import V6.DSpend
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}
variable {δ : Fin D} {C H : Finset (Fin D)} {l n r b N : ℕ}
variable {X : Finset V} {h M : ℕ}
variable {g κ A₀ : ℝ} {wt : V → ℝ}
set_option maxHeartbeats 1600000
variable {ε T τ : ℝ} {m : ℕ}
open Loss

def ActiveEvent (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) (T ε : ℝ) : Prop :=
  ∃ S : Finset (Space P x y), ((univ \ S).card:ℝ) / Fintype.card (Space P x y) ≤ ε ∧
    ∀ Q ∈ S, JointBound G Q.val x y e fixed I l T ε

def JointUniform (T ε : ℝ) (D₀ m₀ : ℕ) : Prop :=
  ∀ {D : ℕ} {V : Type} [Fintype V] {G : Graph V} {P : Color V D}
    {x y : V} {e : Fin D} {I R : Finset (Fin D)} {l : ℕ} {fixed : Bool},
    let m := G.p D x
    D₀ ≤ D → G.Critical D → Frame G P x y → P.miss y e →
    (l:ℝ) ≤ Real.log D →
    (fixed = true → Tp G D y ≤ Real.log D ∧ R = P.missing x \ I ∧
      I ⊆ P.missing x ∧ R.card = 3 ∧ (m:ℝ) ≤ Real.sqrt (Real.log D)) →
    (fixed = false → R = P.missing x ∧ I = P.missing x ∧ m₀ ≤ m ∧
      (l:ℝ) ≤ Real.sqrt m) →
    ActiveEvent G P x y e fixed I l T ε

theorem start_card (crit : G.Critical D) (f : Frame G P x y) :
    (P.missing x).card = G.p D x + 1 := by
  rw [missing_card_start f.B.empty ((f.deg x).le.trans (crit.cap x)),f.deg]
  rfl

theorem uniform_estimates (ht : 0 ≤ T) (ep : 0 < ε) :
    ∃ D₀ m₀ : ℕ, JointUniform T ε D₀ m₀ := by
  let τ := ε/(4*T+2)
  have pt : 0 < τ := by unfold τ; positivity
  obtain ⟨h,hr⟩ := exists_nat_gt (1/τ)
  have hp : 0 < (h:ℝ) := lt_trans (by positivity) hr
  have hh := Nat.cast_pos.mp hp
  have hv : 1/(h:ℝ) ≤ τ := (div_le_iff₀ hp).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ pt).mp hr.le)
  obtain ⟨D₁,m₁,small⟩ := scalar_thresholds (mul_pos ep pt)
  refine ⟨max (max D₁ (rangeD h)) (max h 2),max m₁ (rangeM h),?_⟩
  intro D V inst G P x y e I R l fixed m hD crit f he hl hf hu
  obtain ⟨⟨hd₁,hd₂⟩,hdh,hd⟩ := (show (D₁ ≤ D ∧ rangeD h ≤ D) ∧ h ≤ D ∧ 2 ≤ D by
    simpa only [max_le_iff] using hD)
  have dp : 0 < (G.deg x:ℝ) := Nat.cast_pos.mpr (crit.deg_pos x)
  have Dp : 0 < (D:ℝ) := dp.trans_le (Nat.cast_le.mpr (crit.cap x))
  have hv' := (one_div_le_one_div_of_le hp (Nat.cast_le.mpr hdh)).trans hv
  have hk : (P.missing x).card = m+1 := start_card crit f
  have dsum : G.deg x + m = D := Nat.add_sub_of_le (crit.cap x)
  let b := paletteSize fixed I l
  let M := ⌊(Real.log D)^2⌋₊
  have cond (q : Space P x y) :=
    range_of_size hd₂ (show (q.val.missing x).card = m+1 by rw [DCount.space_A,hk]) hl
      (I:=I) (R:=R) (fixed:=fixed)
      (fun ff => by rw [DCount.space_A]; exact (hf ff).2)
      (fun ff => by
        rw [DCount.space_A]
        obtain ⟨u,v,s,t⟩ := hu ff
        exact ⟨u,v,(le_max_right _ _).trans s,t⟩)
  have isub := fun ff => (hf ff).2.2.1
  have good (ff : fixed = true) : (∑ v ∈ G.N y, (G.p D v:ℝ)) ≤ (D:ℝ)*Real.log D := by
    rw [mul_comm]; exact (div_le_iff₀ Dp).mp (hf ff).1
  have hk' (ff : fixed = true) : 2 ≤ (P.missing x).card := by
    have sub : R ⊆ P.missing x := (hf ff).2.1 ▸ sdiff_subset
    have := card_le_card sub
    have := (hf ff).2.2.2.1
    omega
  let plans := fun q : Space P x y => plan_primed G (LowSquare.sample f q).B e fixed I l
  let F := fun q : Space P x y => firstError G q.val x y e fixed I l
  let E := fun q : Space P x y => costError G (plans q)
  let Y := fun q : Space P x y => Yraw G q.val x y e fixed I l
  have hi (q : Space P x y) (ff : fixed = false) : I = q.val.missing x := by
    rw [DCount.space_A]; exact (hu ff).2.1
  have bm := mean_bootstrap (Space P x y) Y E ((G.deg x:ℝ)*D) (3+bill b M/D)
    (fun q => bootstrap crit (LowSquare.sample f q) ((q.property.2.2 e).mpr he)
      (cond q).1 hh (hi q) (fun _ => (cond q).2.2.1) (plans q))
  have yp : 0 ≤ mean Y := div_nonneg (sum_nonneg fun q _ =>
    Yraw_nonneg G q.val x y e fixed I l) (Nat.cast_nonneg _)
  have total := small (b:=b) (M:=M) (fixed:=fixed) hd₁ (crit.deg_pos x) dsum hk
    (cond (Classical.arbitrary _)).2.2.2 (Nat.floor_le (sq_nonneg _))
    (fun ff => (hf ff).2.2.2.2) (fun ff => (le_max_left _ _).trans (hu ff).2.2.1)
    (firstError_mean crit f hd he isub good hk' l)
    (costError_mean crit f hd he isub good plans) yp bm
  obtain ⟨S,pS,uS⟩ := exceptional F E dp Dp (show 0 ≤ bill b M by unfold bill; positivity)
    pt (fun q => firstError_nonneg G q.val x y e fixed I l)
    (fun q => costError_nonneg G (plans q)) total
  refine ⟨S,pS,fun q hq => ?_⟩
  exact event_point crit (LowSquare.sample f q) ((q.property.2.2 e).mpr he)
    (cond q).1 hh (hi q) (fun _ => (cond q).2.2.1) (plans q) ht pt hv hv'
    (by unfold τ; rw [mul_div_cancel₀ _ (by positivity : 4*T+2 ≠ 0)]) (uS q hq)

end
end V6.Joint
