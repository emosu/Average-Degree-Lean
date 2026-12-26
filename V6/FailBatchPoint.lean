import V6.FailBatchData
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
set_option maxHeartbeats 2400000
namespace Batch
variable (B : Batch G P x y e A I n) {L : V → ℝ} {K : ℝ}

def deficits (Q : Space P x y) := (∑ z ∈ B.SZ Q, (G.p D z:ℝ))/D
def reserveFee (L : V → ℝ) (Q : Space P x y) :=
  reservedSet G Q.val L (B.SZ Q) (A \ I)/(D:ℝ)^3
def adaptiveFee (Q : Space P x y) :=
  charge G Q.val (B.SZ Q) (B.q Q).omitSet/(D:ℝ)^3

theorem seen_coeff (hn : 0 ≤ α) : 0 ≤ coeff true α := by
  unfold coeff
  split
  · rename_i h
    exact mul_nonneg hn (by linarith only [h.2])
  · norm_num

theorem walk_point (crit : G.Critical D) (frame : Frame G P x y) (Q : Space P x y)
    (hn : 0 ≤ α) (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ reference G D t)
    (lb : ∀ t, L t ≤ α*D) :
    (∑ z ∈ B.SZ Q, T2 G D L z)/(D:ℝ) ≤
      (B.q Q).mass L/(D:ℝ)^3 + coeff true α*((B.SZ Q).card/(D:ℝ)) +
      ((A.card:ℝ)+1)/D + B.deficits Q/D + B.reserveFee L Q + B.adaptiveFee Q := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((crit.deg_pos x).trans_le (crit.cap x))
  let U := B.q Q
  have le (t) := (cap t).trans (ref_le G D t)
  have h := preliminary_normalized (fixed:=true) (α:=α) (S:=U.S) (W:=U.W)
    crit U.frame lp le (fun _ _ => lb) (A:=U.A) (fun z hz => U.edge hz)
    (fun z hz => U.fail.size z (U.sub hz)) e I
  rw [B.first_set Q] at h
  have a : G.deg x/(D:ℝ) ≤ 1 := (div_le_one dp).mpr (Nat.cast_le.mpr (crit.cap x))
  have b : L x / D ≤ A.card/(D:ℝ) := div_le_div_of_nonneg_right
    ((le x).trans (Nat.cast_le.mpr (B.ha.symm ▸ Joint.deficit frame x))) dp.le
  have c : (U.S.card:ℝ)/D ≤ 1 := unit_rate (Nat.cast_pos.mp dp) _ (U.card crit)
  have bound : (G.deg x/(D:ℝ))*(L x/D)*(U.S.card/(D:ℝ)) ≤ (A.card:ℝ)/D :=
    (mul_le_of_le_one_right (mul_nonneg (by positivity) (div_nonneg (lp x) dp.le)) c).trans
      ((mul_le_of_le_one_left (div_nonneg (lp x) dp.le) a).trans b)
  have blank : (U.S.card:ℝ)/(D:ℝ)^2 ≤ 1/(D:ℝ) := by
    rw [sq,← div_div]
    exact div_le_div_of_nonneg_right c dp.le
  have m := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (show (Q.val.seen U.S U.W).card ≤ U.S.card from card_le_card (filter_subset _ _))) dp.le)
    (seen_coeff hn)
  refine h.trans (add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) le_rfl)
  · rw [add_assoc _ _ ((U.S.card:ℝ)/_)]
    refine add_le_add (add_le_add le_rfl m) ?_
    rw [add_div]
    exact add_le_add bound blank
  · unfold deficits
    rw [div_div,sq]
    exact le_rfl

end Batch

end
end V6.FailWalk