import V6.JointEdge
import Mathlib.Tactic.Positivity

/-! Heavy lists are charged once to their color in the next layer. All
other lists are paid at the threshold for the current layer. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
    {x y t v : V} {e c δ : Fin D} {I R C K : Finset (Fin D)}
    {H : V → Fin D → Finset (Fin D)} {p q : V × V} {fixed : Bool} {j n b r l M : ℕ}

variable {g W : ℝ}

private theorem split_charge {A : Type} (E : Finset A) (w : A → ℕ) (M : ℕ)
    (hg : 0 ≤ g) (W : ℝ) :
    (∑ p ∈ E, min (g*w p) W) ≤ (E.card:ℝ)*(g*M) +
      ((E.filter fun p => M < w p).card:ℝ)*W := by
  have cap (p : A) (_ : p ∈ E) :
      min (g*w p) W ≤ g*M + (if M < w p then W else 0) := by
    split
    · exact (min_le_right _ _).trans (le_add_of_nonneg_left (by positivity))
    · rename_i h
      rw [add_zero]
      exact (min_le_left _ _).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_gt h)) hg)
  have u := sum_le_sum cap
  rwa [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at u

theorem one_charge (h : G.Critical D) (f : Frame G P x y)
    (a : Room P x I R fixed l b r n) (budget : 2*b+j+10 ≤ n)
    (sup : ∀ d ∈ C, Supply P x y d R fixed j n r)
    (size : b+1 ≤ M) (threshold : fixed = true → Real.log D ≤ (M:ℝ))
    (e : Fin D) (H : V → Fin D → Finset (Fin D)) (hg : 0 ≤ g) (hW : 0 ≤ W)
    (c : Fin D) :
    (∑ p ∈ colored G P x y e fixed I l R H C c,
      min (g*(edgeList P x e R fixed H C c p).card) W) ≤
      (if c ∈ (P.missing x)ᶜ then 6*(2*(b:ℝ)+1)*g*M else 0) +
      (if c ∈ nextColors P x y e (primed G P x y e fixed I l) I R fixed l M C then W else 0) := by
  let E := colored G P x y e fixed I l R H C c
  let w := fun p => (edgeList P x e R fixed H C c p).card
  refine (split_charge E w M hg W).trans (add_le_add ?_ ?_)
  · split
    · have s : (E.card:ℝ) ≤ 6*(2*(b:ℝ)+1) := by
        exact_mod_cast colored_bound h f a budget sup e H c
      rw [mul_assoc (6*(2*(b:ℝ)+1))]
      exact mul_le_mul_of_nonneg_right s (by positivity)
    · rename_i hx
      have em : E = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨_,hp⟩
        exact hx (mem_compl.mpr (mt mem_missing.mp (colored_outside f.B a sup hp)))
      simp only [em,card_empty,Nat.cast_zero,zero_mul,le_refl]
  split
  · have ub : ((E.filter fun p => M < w p).card:ℝ) ≤ 1 := by
      exact_mod_cast colored_heavy h f a budget sup size threshold e H c
    exact mul_le_of_le_one_left hW ub
  · rename_i hc
    have em : E.filter (fun p => M < w p) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨p,hp⟩
      obtain ⟨he,heavy⟩ := mem_filter.mp hp
      obtain ⟨hv,tx,vt,al,free,_⟩ := (mem_filter.mp he).2
      exact hc (mem_filter.mpr ⟨mem_univ _,p.1,hv,p.2,tx,vt,H p.1 c,al,free,heavy⟩)
    simp only [em,card_empty,Nat.cast_zero,zero_mul,le_refl]

theorem colored_sum (h : G.Critical D) (f : Frame G P x y)
    (a : Room P x I R fixed l b r n) (budget : 2*b+j+10 ≤ n)
    (sup : ∀ d ∈ C, Supply P x y d R fixed j n r)
    (size : b+1 ≤ M) (threshold : fixed = true → Real.log D ≤ (M:ℝ))
    (e : Fin D) (H : V → Fin D → Finset (Fin D)) (hg : 0 ≤ g) (hW : 0 ≤ W) :
    (∑ c, ∑ p ∈ colored G P x y e fixed I l R H C c,
      min (g*(edgeList P x e R fixed H C c p).card) W) ≤
    (G.deg x:ℝ)*(6*(2*(b:ℝ)+1)*g*M) +
      ((nextColors P x y e (primed G P x y e fixed I l) I R fixed l M C).card:ℝ)*W := by
  have cp := h.cap x
  have miss := missing_card_start f.B.empty ((f.deg x).le.trans cp)
  rw [f.deg] at miss
  have card : ((P.missing x)ᶜ.card:ℝ) ≤ G.deg x := by
    rw [card_compl,Fintype.card_fin]
    exact_mod_cast (show D - (P.missing x).card ≤ G.deg x by omega)
  have u := sum_le_sum (s:=univ) fun c _ =>
    one_charge h f a budget sup size threshold e H hg hW c
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at u
  exact u.trans (add_le_add (mul_le_mul_of_nonneg_right card (by positivity)) le_rfl)

end
end V6.Joint
