import V6.DSpend
import V6.DExceptLong
import V6.DLongNumeric
namespace V6.DCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}

open Loss
set_option maxHeartbeats 1800000

theorem base_sizes (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e) :
    (P.missing x).card + G.deg x = D+1 ∧ 2 ≤ G.deg x ∧
    (P.outside x e).card = G.deg x - 2 := by
  have hd := h.cap x
  have hv : e ∉ P.missing x := fun hi =>
    f.B.block.disj f.B.ne f.B.empty (mem_missing.mp hi) he
  have ma : (P.missing x).card = D - G.deg x + 1 := by
    rw [missing_card_start f.B.empty ((f.deg x).le.trans hd), f.deg]
  have m := card_le_univ (insert e (P.missing x))
  rw [card_insert_of_not_mem hv,ma,Fintype.card_fin] at m
  have o : P.outside x e = (insert e (P.missing x))ᶜ := by
    ext l
    simp only [outside,mem_filter,mem_univ,true_and,mem_compl,mem_insert,mem_missing,
      not_or,and_comm,ne_eq]
  rw [o,card_compl,card_insert_of_not_mem hv,ma,Fintype.card_fin]
  omega

def destRate (P : Color V D) (x y : V) (e : Fin D) :=
  1/(D:ℝ) * mean (fun Q : Space P x y => ((longV Q.val x y e).card:ℝ))

/-- Lemma 4.1. M can be any upper bound on the deterministic weight.
The proof uses only the weaker cap by (p(t)-2)₊. -/
theorem lemma_4_1 (h : G.Critical D) (f : Frame G P x y)
    (he : P.miss y e) (root : 12 ≤ G.p D x)
    (w : V → ℝ) (M : ℝ)
    (pos : ∀ t, 0 ≤ w t) (ub : ∀ t, w t ≤ M)
    (cost : ∀ t, w t ≤ ((G.p D t - 2 : ℕ) : ℝ)) :
    (1/(D:ℝ))^2 * mean (fun Q : Space P x y => through G w (longV Q.val x y e)) ≤
    DCost D (G.deg x) (P.missing x).card (destRate P x y e) (w x) M := by
  let W := fun Q : Space P x y => longV Q.val x y e
  let k := (P.missing x).card
  let o := (P.outside x e).card
  let Y := fun Q : Space P x y => (k:ℝ)/(k-8)*
    ((o:ℝ)*(((o:ℝ)-1)*EP.Dk k + EP.theta k*(W Q).card))
  obtain ⟨ks,hd,os⟩ := base_sizes h f he
  unfold Graph.p at root
  have hk : 13 ≤ k := by unfold k; omega
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have kp' : (0:ℝ) < (k:ℝ)-8 := sub_pos.mpr (by exact_mod_cast (by omega : 8 < k))
  have mc := sum_mixed_long (x := x) (y := y) (P := P) rfl hk (P.outside x e)
  have rc : (rawSum P x y e 8 W : ℝ) / ((k:ℝ)-8) ≤ ∑ Q, Y Q := by
    have u := sum_raw_long (P := P) rfl hk (P.outside x e) W
    have v := mul_le_mul_of_nonneg_left u (div_nonneg kp.le kp'.le)
    unfold Y
    rw [← mul_sum]
    refine le_trans (le_of_eq ?_) v
    change (rawSum P x y e 8 W : ℝ) / ((k:ℝ)-8) =
      (k:ℝ)/(k-8) * ((rawSum P x y e 8 W : ℝ)/k)
    field_simp
    ring
  have adj (Q : Space P x y) (v) (hv : v ∈ W Q) : Q.val.adj x v := by
    obtain ⟨a,ea,_⟩ := (mem_filter.mp hv).2
    exact ⟨a,ea⟩
  have exc (Q : Space P x y) (v) (hv : v ∈ W Q) :=
    long_except2 (LowSquare.sample f Q).B ((Q.property.2.2 e).mpr he)
      (by rw [space_A]; exact hk) hv
  have fee := spend h f he w M pos ub cost W 8 8 0 adj exc
    (fun _ => .inl ⟨rfl,rfl,rfl⟩) (by change 8 < k; omega) _ mc Y
    (by simpa only [Nat.cast_ofNat] using rc)
  apply long_numeric (k := k) (o := o) (by omega) hd hk os (w x) M
    (fun Q => ((W Q).card:ℝ)) (fun Q => through G w (W Q))
  simpa only [Nat.cast_zero,zero_div,add_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Y,k,o] using fee


end
end V6.DCount
