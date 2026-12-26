import V6.JointEdgeSumBase
import V6.JointPalette

/-! Return from the one-color charges to the original ordered walks.
Color classes with no counted labels contribute zero. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
    {x y t v : V} {e c δ : Fin D} {I R C K : Finset (Fin D)}
    {H : V → Fin D → Finset (Fin D)} {p q : V × V} {fixed : Bool} {j n b r l M : ℕ}

variable {g W : ℝ}

private theorem sum_pairs (X : Finset V) (T : V → Finset V)
    (E : Finset (V × V)) (f : V → V → ℝ) (w : V × V → ℝ)
    (nonneg : ∀ p, 0 ≤ w p)
    (cap : ∀ v ∈ X, ∀ t ∈ T v, f v t ≤ if (v,t) ∈ E then w (v,t) else 0) :
    (∑ v ∈ X, ∑ t ∈ T v, f v t) ≤ ∑ p ∈ E, w p := by
  let F (p) := if p ∈ E then w p else 0
  have pos (p) : 0 ≤ F p := by unfold F; split; exact nonneg _; exact le_rfl
  have eq : (∑ p : V × V, F p) = ∑ p ∈ E, w p := by
    unfold F
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [← eq,Fintype.sum_prod_type]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ X)
    (fun _ _ _ => sum_nonneg fun _ _ => pos _))
  apply sum_le_sum
  intro v hv
  refine (sum_le_sum (cap v hv)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => pos _

private theorem outer_color (X : Finset V) (T : V → Finset V)
    (f : V → V → Fin D → ℝ) :
    (∑ v ∈ X, ∑ t ∈ T v, ∑ c, f v t c) = ∑ c, ∑ v ∈ X, ∑ t ∈ T v, f v t c := by
  have eq (v) : (∑ t ∈ T v, ∑ c, f v t c) = ∑ c, ∑ t ∈ T v, f v t c := sum_comm
  simp_rw [eq]
  exact sum_comm

theorem regular_sum_le (plan : Plan P x y e fixed I l (primed G P x y e fixed I l))
    (R C : Finset (Fin D)) (hg : 0 ≤ g) (hW : 0 ≤ W) :
    (∑ v ∈ primed G P x y e fixed I l, ∑ t ∈ (G.N v).erase x, ∑ c,
      if P.edge v t c ∧ regular P x y v fixed I l c then
        min (g*(counts P x t e R fixed (plan.H v c) C).card) W else 0) ≤
    ∑ c, ∑ p ∈ colored G P x y e fixed I l R plan.H C c,
      min (g*(edgeList P x e R fixed plan.H C c p).card) W := by
  rw [outer_color]
  apply sum_le_sum
  intro c _
  apply sum_pairs
  · exact fun p => le_min (mul_nonneg hg (Nat.cast_nonneg _)) hW
  intro v hv t ht
  have pos : 0 ≤ min (g*(edgeList P x e R fixed plan.H C c (v,t)).card) W :=
    le_min (mul_nonneg hg (Nat.cast_nonneg _)) hW
  split
  · rename_i ok
    obtain ⟨edge,reg⟩ := ok
    obtain ⟨allow,nc⟩ := plan.good v hv c reg
    by_cases nonempty : (counts P x t e R fixed (plan.H v c) C).Nonempty
    · have E : (v,t) ∈ colored G P x y e fixed I l R plan.H C c :=
        mem_filter.mpr ⟨mem_univ _,hv,(mem_erase.mp ht).1,edge,allow,nc,nonempty⟩
      rw [if_pos E]
      exact le_rfl
    rw [not_nonempty_iff_eq_empty.mp nonempty,card_empty,Nat.cast_zero,mul_zero,min_eq_left hW]
    split <;> first | exact pos | exact le_rfl
  · split <;> first | exact pos | exact le_rfl

theorem regular_sum (h : G.Critical D) (f : Frame G P x y)
    (a : Room P x I R fixed l b r n) (budget : 2*b+j+10 ≤ n)
    (sup : ∀ d ∈ C, Supply P x y d R fixed j n r)
    (size : b+1 ≤ M) (threshold : fixed = true → Real.log D ≤ (M:ℝ))
    (plan : Plan P x y e fixed I l (primed G P x y e fixed I l))
    (hg : 0 ≤ g) (hW : 0 ≤ W) :
    (∑ v ∈ primed G P x y e fixed I l, ∑ t ∈ (G.N v).erase x, ∑ c,
      if P.edge v t c ∧ regular P x y v fixed I l c then
        min (g*(counts P x t e R fixed (plan.H v c) C).card) W else 0) ≤
    (G.deg x:ℝ)*(6*(2*(b:ℝ)+1)*g*M) +
      ((nextColors P x y e (primed G P x y e fixed I l) I R fixed l M C).card:ℝ)*W :=
  (regular_sum_le plan R C hg hW).trans
    (colored_sum h f a budget sup size threshold e plan.H hg hW)

end
end V6.Joint
