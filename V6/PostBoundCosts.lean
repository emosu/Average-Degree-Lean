import V6.PostBoundBase
import V6.FinalCostBase
import V6.LateBound

/-! Section 5. The common cost of the opening sweeps, the allowance for
extra bans, and the direct bound for the shorter range. -/
namespace V6.DCount.Post
open Color Graph Graph.Chain Finset Dispatch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {D n k j : ℕ} {G : Graph V} {P : Color V D}
  {x y z t : V} {e : Fin D} {d₀ b₀ : ℝ}
  {S : Space P x y → Finset V} {W : Space P x y → V → Finset (Fin D)}
  {a : Space P x y → V → Fin D}

theorem later_cost (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hD : 36 ≤ D) (hk : (P.missing x).card = k)
    (hj : j = 1 ∨ j = 2) (eq : k = n+j) (hn : 11 ≤ n) (hd : 0 < d₀)
    (ha : ∀ Q, ∀ z ∈ S Q, n ≤ (choices Q.val x (W Q z) (a Q z) e).card) :
    Loss.mean (fun Q => later Q.val x e (W Q) (a Q) (S Q)) / (d₀*(D:ℝ)^3) ≤
      stageI k D n d₀ (G.deg x) - Saving.omega' k n*Saving.f D*avgB P x y e k/d₀ := by
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have op := (Saving.omega_pos (k := k) (by omega) hn).le.trans (Saving.omega_le hj eq hn)
  have cost := Late.post_bound h f he (by omega) hD
  rw [avg_residual h f he hD hk,← Saving.f_scaled hD] at cost
  have b := (later_drop e S W a hk hj eq hn ha).trans (mul_le_mul_of_nonneg_left cost op)
  refine (div_le_div_of_nonneg_right b (show 0 ≤ d₀*(D:ℝ)^3 by positivity)).trans_eq ?_
  unfold stageI
  field_simp
  ring

theorem fee_cost (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hk : (P.missing x).card = k) (hd : 0 < d₀)
    (size : Loss.mean (fun Q => ((S Q).card:ℝ)) = b₀*d₀*D) (n : ℕ) :
    Loss.mean (fun Q => ((S Q).card:ℝ) * fee P x e n) / (d₀*(D:ℝ)^3) ≤
      stageE k D n b₀ (G.deg x) := by
  have b := Direct.normalize h f he S hd size (fun _ _ => fee P x e n)
    (Escape.F1 n) (Escape.F2 n) (fun _ _ _ => le_rfl)
  simpa only [sum_const,nsmul_eq_mul,hk,stageE] using b

theorem earlier_cost (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hk : (P.missing x).card = k) (hn : 11 ≤ n) (hd : 0 < d₀)
    (size : Loss.mean (fun Q => ((S Q).card:ℝ)) = b₀*d₀*D)
    (ha : ∀ Q, ∀ z ∈ S Q, n ≤ (choices Q.val x (W Q z) (a Q z) e).card) :
    Loss.mean (fun Q => earlier Q.val x e (W Q) (a Q) (S Q)) / (d₀*(D:ℝ)^3) ≤
      stageDirect k D b₀ (G.deg x) := by
  have b := Direct.direct_mean h f he S hd size
    (fun Q z => choices Q.val x (W Q z) (a Q z) e)
    (fun Q _ _ => by rw [← space_A Q]; exact sdiff_subset)
    (fun Q z hz => (show 2 ≤ n by omega).trans (ha Q z hz))
  simpa only [earlier,stageDirect,hk,space_O] using b

theorem direct_sum (P : Color V D) (x y : V) (e : Fin D) (W : V → Finset (Fin D))
    (a : V → Fin D) (S : Finset V) (hn : 11 ≤ n)
    (ha : ∀ z ∈ S, n ≤ (choices P x (W z) (a z) e).card) :
    count P x y e W a S ≤ later P x e W a S + (S.card:ℝ)*fee P x e n + earlier P x e W a S := by
  have b := sum_le_sum (s := S) (fun z hz =>
    triples_bound (y := y) (z := z) (ha z hz) hn)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at b
  refine b.trans_eq ?_
  unfold fee earlier later
  ring

theorem direct (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hD : 36 ≤ D) (hk : (P.missing x).card = k)
    (hj : j = 1 ∨ j = 2) (eq : k = n+j) (hn : 11 ≤ n) (early : k ≤ 18) (hd : 0 < d₀)
    (size : Loss.mean (fun Q => ((S Q).card:ℝ)) = b₀*d₀*D)
    (ha : ∀ Q, ∀ z ∈ S Q, n ≤ (choices Q.val x (W Q z) (a Q z) e).card) :
    Loss.mean (fun Q => count Q.val x y e (W Q) (a Q) (S Q)) / (d₀*(D:ℝ)^3) ≤
      FiniteCost j k D n d₀ b₀ (G.deg x) - Saving.f D*avgR P x y e S n/d₀ := by
  have kl : 11 ≤ k := by omega
  refine final_direct hj eq hn early hD hd (avgB_nonneg kl) (avgR_le kl hn) ?_
  have b := avg_mono (fun Q : Space P x y => direct_sum Q.val x y e (W Q) (a Q) (S Q) hn (ha Q))
  have eqf (Q : Space P x y) : fee Q.val x e n = fee P x e n := by rw [fee,space_A,space_O,fee]
  simp only [avg_add,eqf] at b
  refine (div_le_div_of_nonneg_right b (show 0 ≤ d₀*(D:ℝ)^3 by positivity)).trans ?_
  rw [add_div,add_div]
  exact add_le_add (add_le_add (later_cost h f he hD hk hj eq hn hd ha) (fee_cost h f he hk hd size n))
    (earlier_cost h f he hk hn hd size ha)

end
end V6.DCount.Post