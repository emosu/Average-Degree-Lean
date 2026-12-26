import V6.Lemma65
import V6.AsUpperBase
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint FailWalk DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n k N M : ℕ} {P : Color V D} {G : Graph V}
    {x y v t : V} {e : Fin D} {A I : Finset (Fin D)} {ε : ℝ}


def spot (D : ℕ) (X : Finset V) := (X.card:ℝ)/D

def Qualifies (G : Graph V) (D : ℕ) (x : V) (ε : ℝ) (X : Finset V) :=
  let d := (G.deg x:ℝ)
  let U := ∑ v ∈ X, (G.p D v:ℝ)
  let q := spot D X
  let T := (24:ℝ)
  ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ U/d ≤ 1-z+ε ∧
    ∀ (wt : V → ℝ) (g κ A₀ r : ℝ), 0 ≤ κ → κ ≤ g → g ≤ T → 0 ≤ A₀ → A₀ ≤ T →
      0 ≤ r → r ≤ T → (∀ t, wt t ≤ g * L₀ G D t) → (∀ t, wt t ≤ κ * L₀ G D t + A₀) →
      walks G x X wt/(d*D) ≤ (1-z)*q*g + 2/3*z*κ + ε ∧
      r/d*U + walks G x X wt/(d*D) ≤ max (q*g+r) (2*κ/3) + ε


structure Choice (G : Graph V) (D : ℕ) (x : V) (ε : ℝ) where
  X : Finset V
  sub : X ⊆ G.N x
  valid : Qualifies G D x ε X
  best : ∀ Y ⊆ G.N x, Qualifies G D x ε Y → Y.card ≤ X.card

theorem select_set (G : Graph V) (D : ℕ) (x : V) (ep : 0 ≤ ε) :
    Nonempty (Choice G D x ε) := by
  let sets := (G.N x).powerset.filter (Qualifies G D x ε)
  have em : ∅ ∈ sets := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),0,le_rfl,zero_le_one,?_,?_⟩
    · simp only [sum_empty,zero_div]; linarith
    intro wt g κ a r hk kg _ _ _ hr _ _ _
    simp only [walks,sum_empty,zero_div,spot,card_empty,Nat.cast_zero,mul_zero,zero_mul,
      zero_div,zero_add]
    exact ⟨ep,add_nonneg ((le_max_left _ _).trans' hr) ep⟩
  obtain ⟨X,hX,m⟩ := exists_max_image sets Finset.card ⟨_,em⟩
  obtain ⟨h,s⟩ := mem_filter.mp hX
  exact ⟨X,mem_powerset.mp h,s,fun Y ys p => m Y (mem_filter.mpr ⟨mem_powerset.mpr ys,p⟩)⟩

namespace Choice
variable (c : Choice G D x ε)

def q := spot D c.X

theorem bounds : 0 ≤ c.q ∧ c.q ≤ (G.deg x:ℝ)/D :=
  ⟨by unfold q spot; positivity,div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card c.sub)) (Nat.cast_nonneg _)⟩

theorem compare {fixed : Bool} (frame : Frame G P x y)
    (ok : JointBound G P x y e fixed I l 24 ε) :
    (primed G P x y e fixed I l).card ≤ c.X.card :=
  c.best _ ((primed_subset_erase frame).trans (erase_subset _ _)) ok

theorem compare_mean {fixed : Bool} (h : G.Critical D) (frame : Frame G P x y)
    (ok : ActiveEvent G P x y e fixed I l 24 ε) :
    mean (fun Q : Space P x y => spot D (primed G Q.val x y e fixed I l)) ≤ c.q + ε := by
  obtain ⟨S,b,s⟩ := ok
  have d : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  have point (Q : Space P x y) : spot D (primed G Q.val x y e fixed I l) ≤ c.q +
      if Q ∈ univ \ S then 1 else 0 := by
    have f := LowSquare.sample frame Q
    by_cases u : Q ∈ S
    · rw [if_neg (fun m => (mem_sdiff.mp m).2 u),add_zero]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (c.compare f (s Q u))) d.le
    rw [if_pos (mem_sdiff.mpr ⟨mem_univ _,u⟩)]
    exact ((div_le_one d).mpr (Nat.cast_le.mpr ((size_primed f).trans (h.cap _)))).trans
      (le_add_of_nonneg_left c.bounds.1)
  have m := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun Q _ => point Q)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Space P x y)))
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one,add_div,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'] at m
  exact m.trans (add_le_add le_rfl b)

end Choice

end
end V6.Asym