import V6.JointUniform
import V6.JointReserve
/-! Lemma 6.3. The two bounds have a common random witness. 
The level can depend on the reserve, as in the preceding telescoping argument. -/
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

def JointProduct (T ε : ℝ) (D₀ : ℕ) : Prop :=
  ∀ {D : ℕ} {V : Type} [Fintype V] {G : Graph V} {P : Color V D}
    {x y : V} {e : Fin D}, D₀ ≤ D → G.Critical D → Frame G P x y → P.miss y e →
    Tp G D y ≤ Real.log D → 3 ≤ G.p D x → (G.p D x:ℝ) ≤ Real.sqrt (Real.log D) →
    ∀ l : Reserves (P.missing x) → ℕ, (∀ R, (l R:ℝ) ≤ Real.log D) →
    ∃ S : Finset (Space P x y × Reserves (P.missing x)),
      ((univ \ S).card:ℝ) / Fintype.card (Space P x y × Reserves (P.missing x)) ≤ ε ∧
      ∀ q ∈ S, JointBound G q.1.val x y e true (P.missing x \ q.2.val) (l q.2) T ε

theorem lemma_6_3 (ht : 0 ≤ T) (ep : 0 < ε) :
    ∃ D₀ m₀ : ℕ, JointUniform T ε D₀ m₀ ∧ JointProduct T ε D₀ := by
  obtain ⟨D₀,m₀,H⟩ := uniform_estimates ht ep
  refine ⟨D₀,m₀,H,?_⟩
  intro D V inst G P x y e hd crit f he good low high l hl
  have hc : 3 ≤ (P.missing x).card := by rw [start_card crit f]; omega
  apply reserve_product hc (fun (q : Space P x y) R =>
    JointBound G q.val x y e true (P.missing x \ R.val) (l R) T ε)
  intro R
  refine H (R:=R.val) (fixed:=true) hd crit f he (hl R) (fun _ =>
    ⟨good,?_,sdiff_subset,R.property.2,high⟩) (by simp)
  ext i
  simp only [mem_sdiff]
  constructor
  · intro hi
    exact ⟨R.property.1 hi,fun h => h.2 hi⟩
  · rintro ⟨hi,h⟩
    exact Classical.byContradiction fun hn => h ⟨hi,hn⟩

end
end V6.Joint
