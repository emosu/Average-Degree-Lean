import V6.Lemma41
import V6.DExcept
import V6.ShortAvg
import V6.DShortY
namespace V6.DCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}

set_option maxHeartbeats 2500000

theorem short_bound (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hd : 36 ≤ D) (root : 3 ≤ G.p D x) (b : V → ℝ)
    (pos : ∀ t, 0 ≤ b t) (ub : ∀ t, b t ≤ 9)
    (cap : ∀ t, b t ≤ ((G.p D t - 2 : ℕ) : ℝ))
    (maxi : ∀ v ∈ G.N x, (∑ t ∈ G.N v, b t) ≤ ∑ t ∈ G.N y, b t) :
    T2 G D b x ≤ ShortCost.E D (↑(D - G.deg x : ℕ)) := by
  let k := (P.missing x).card
  let o := (P.outside x e).card
  let W := fun Q : Space P x y => shortV Q.val x y e
  obtain ⟨ks,hx,os⟩ := base_sizes h f he
  have hm : G.p D x + 1 = k := by have := h.cap x; unfold Graph.p k; omega
  have hk : 4 ≤ k := by omega
  have bx : b x ≤ min ((k:ℝ)-3) 9 := by
    apply le_min _ (ub x)
    refine (cap x).trans ?_
    rw [← hm, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 2 ≤ G.p D x by omega)]
    push_cast
    linarith
  have hq (Q : Space P x y) : 4 ≤ (Q.val.missing x).card := by rw [space_A]; exact hk
  have hy (Q : Space P x y) : Q.val.miss y e := (Q.property.2.2 _).mpr he
  have r (Q : Space P x y) := shortY h (LowSquare.sample f Q) (hy Q) (hq Q) b ub cap
  let R := fun Q => (r Q).choose
  have sub (Q) : R Q ⊆ P.outside x e := by
    rw [← space_O Q]
    exact (r Q).choose_spec.1
  have strong (Q : Space P x y) : ∀ c ∈ R Q, ∃ t, k - 1 ≤ N Q.val x c t := by
    have u := (r Q).choose_spec.2.1
    unfold k
    rw [← space_A Q]
    exact u
  have adj (Q : Space P x y) (v) (hv : v ∈ W Q) : Q.val.adj x v := by
    obtain ⟨a,ea,_⟩ := (mem_filter.mp hv).2
    exact ⟨a,ea⟩
  have exc (Q : Space P x y) (v) (hv : v ∈ W Q) :=
    short_except2 (LowSquare.sample f Q).B (hy Q) (hq Q) hv
  have triple (Q : Space P x y) (v) (hv : v ∈ W Q) :=
    short_except3 (LowSquare.sample f Q).B (hy Q) (hq Q) hv
  have mc := sum_mixed_short (P := P) (x := x) (y := y) rfl hk (P.outside x e)
  have rc := sum_raw_short (P := P) rfl hk (P.outside x e) W R sub strong
  let Y := fun Q : Space P x y =>
    ((o:ℝ)-(R Q).card)*((o:ℝ)-1+EP.tau k*(W Q).card) +
       ((R Q).card:ℝ)*(2*((o:ℝ)-1)/k+(1-1/(k:ℝ))*(W Q).card)
  have fee := spend h f he b 9 pos ub cap W 1 0 6 adj exc
    (fun Q => .inr ⟨rfl,rfl,triple Q⟩) (by change 0 < k; omega) _ mc Y
    (by rw [Nat.cast_zero, sub_zero]; exact rc)
  refine short_avg (R := R) (W := W) hk ks os hx hd
    (fun Q => shortV_sub (LowSquare.sample f Q) e) (fun Q => card_le_card (sub Q))
    (fun Q => (r Q).choose_spec.2.2) maxi bx ?_
  simpa only [Nat.cast_zero,sub_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Y,k,o] using fee

/-- Lemma 4.2. A nonnegative weight bounded by 9 and by the positive
part of p−2 gives the same conclusion, regardless of its support. -/
theorem lemma_4_2 (h : G.Critical D) (hd : 36 ≤ D) (root : 3 ≤ G.p D x)
    (b : V → ℝ) (pos : ∀ t, 0 ≤ b t) (ub : ∀ t, b t ≤ 9)
    (cap : ∀ t, b t ≤ ((G.p D t - 2 : ℕ) : ℝ)) :
    T2 G D b x ≤ ShortCost.E D (G.p D x) := by
  obtain ⟨u,hu⟩ := h.neighbor x
  obtain ⟨y,hy,maxi⟩ := exists_max_image (G.N x) (fun y => ∑ t ∈ G.N y, b t)
    ⟨u,mem_N.mpr hu⟩
  obtain ⟨P,hb,eq,_⟩ := h.blank (mem_N.mp hy)
  have f : Frame G P x y := ⟨hb,eq⟩
  obtain ⟨e,he⟩ := exists_miss_end hb.empty ((f.deg y).le.trans (h.cap y))
  exact short_bound h f he hd root b pos ub cap maxi

end
end V6.DCount
