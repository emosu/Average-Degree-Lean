import V6.PostBoundCosts
import V6.PostBoundJoint

/-! Section 5. The normalized test count N* for any selected failure
sets and their original witnesses. -/
namespace V6.DCount
open Color Graph Graph.Chain Finset Dispatch Post
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {D n k j : ℕ} {G : Graph V} {P : Color V D}
  {x y : V} {e : Fin D} {d₀ b₀ : ℝ}

/-- The two cases of equation (nstar), with the saving for the original
failure set still displayed. -/
theorem nstar_bound (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hD : 36 ≤ D) (hk : (P.missing x).card = k) (hj : j=1 ∨ j=2)
    (eq : k=n+j) (hn : 11 ≤ n) (hd : 0 < d₀) (hu : d₀ ≤ 1)
    (S : Space P x y → Finset V) (W : Space P x y → V → Finset (Fin D))
    (a : Space P x y → V → Fin D)
    (size : Loss.mean (fun Q => ((S Q).card:ℝ)) = b₀*d₀*D)
    (cap : ∀ Q, ((S Q).card:ℝ) ≤ d₀*D)
    (ha : ∀ Q, ∀ z ∈ S Q, n ≤ (choices Q.val x (W Q z) (a Q z) e).card) :
    Loss.mean (fun Q => ∑ z ∈ S Q, ((Initial.triples Q.val x y z (W Q z) (a Q z) e).card:ℝ)) /
      (d₀*(D:ℝ)^3) ≤ FiniteCost j k D n d₀ b₀ (G.deg x) -
      Saving.f D * (Loss.mean (fun Q => ((Saving.R Q.val x e (S Q) n).card:ℝ)) / D) / d₀ := by
  by_cases early : k ≤ 18
  · exact Post.direct h f he hD hk hj eq hn early hd size ha
  have kl : 11 ≤ k := by omega
  refine final_joint hj eq hn (by omega) hD hd hu (avgB_nonneg kl)
    (avgR_le (S := S) kl hn) ?_ (avgR_nonneg (S := S))
  have b := avg_mono (fun Q : Space P x y => joint_sum Q.val x y e (W Q) (a Q) (S Q) hn (ha Q))
  have eqf (Q : Space P x y) : fee Q.val x e n = fee P x e n := by rw [fee,space_A,space_O,fee]
  have eqk (Q : Space P x y) : (Q.val.missing x).card = k := by rw [space_A,hk]
  simp only [avg_add,eqf,eqk] at b
  refine (div_le_div_of_nonneg_right b (show 0 ≤ d₀*(D:ℝ)^3 by positivity)).trans ?_
  rw [add_div,add_div,add_div]
  exact add_le_add (add_le_add (add_le_add
    (later_cost h f he hD hk hj eq hn hd ha) (fee_cost h f he hk hd size n))
    (table_bound h f he hD hk kl hn hd cap))
    (excess_mean hD hk hj eq (by omega) hd cap e W a)

end
end V6.DCount