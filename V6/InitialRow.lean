import V6.DWeight
import V6.FanBounds

/-! The exclusions in the first paragraph of the proof of Lemma 4.3. -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {l : V → ℝ} {B : ℝ}

def painted (P : Color V D) (w : V) (F : Finset (Fin D)) : Finset V :=
  univ.filter fun t => ∃ g ∈ F, P.edge w t g

theorem painted_bound (P : Color V D) (w : V) (F : Finset (Fin D)) :
    (painted P w F).card ≤ (F \ P.missing w).card := by
  have r : ∀ t ∈ painted P w F, ∃ g, g ∈ F ∧ P.edge w t g :=
    fun _ ht => (mem_filter.mp ht).2
  by_cases hp : (painted P w F).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hp, card_empty]; exact Nat.zero_le _
  obtain ⟨u₀,hu₀⟩ := hp
  let col (t : V) := if h : t ∈ painted P w F then (r t h).choose else
    (r u₀ hu₀).choose
  classical
  apply card_le_card_of_injOn col
  · intro t ht
    change col t ∈ _
    unfold col
    rw [dif_pos ht]
    obtain ⟨hg,hh⟩ := (r t ht).choose_spec
    exact mem_sdiff.mpr ⟨hg,fun hm => mem_missing.mp hm ⟨_,hh⟩⟩
  · intro t ht u hu eq
    change t ∈ painted P w F at ht
    change u ∈ painted P w F at hu
    change col t = col u at eq
    unfold col at eq
    rw [dif_pos ht,dif_pos hu] at eq
    have e₁ := (r t ht).choose_spec.2
    rw [eq] at e₁
    exact P.det e₁ (r u hu).choose_spec.2

theorem ellrow (h : G.Critical D) (hd : 12 ≤ D)
    (cap : ∀ t, l t ≤ max ((G.p D t:ℝ)-11) 0) (w : V) :
    ∑ t ∈ G.N w, l t ≤ ((D:ℝ)-12)^2/4 := by
  have c : (G.deg w:ℝ) ≤ D := by exact_mod_cast h.cap w
  have d : (12:ℝ) ≤ D := by exact_mod_cast hd
  have m : max ((G.deg w:ℝ)-1-11) 0 ≤ (D:ℝ)-12 :=
    max_le (by linarith) (by linarith)
  have a := pow_le_pow_left₀ (le_max_right _ _) m 2
  refine (sum_le_sum fun t _ => cap t).trans ((h.eq21 w 11 (by norm_num)).trans ?_)
  linarith

def cells (G : Graph V) (P : Color V D) (x y z w : V) (a e : Fin D)
    (F : Finset (Fin D)) : Finset V :=
  (G.N w).filter fun t => t ≠ x ∧ t ≠ z ∧
    ∃ g, P.edge w t g ∧ g ∉ F ∧ (w = x → t ≠ y ∧ g ≠ a ∧ g ≠ e)

theorem paint_pay (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ B)
    (P : Color V D) (w : V) (H : Finset (Fin D)) (U : Finset V) :
    (∑ t ∈ U, if t ∈ painted P w H then l t else (0:ℝ)) ≤ H.card * B := by
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ B (fun t _ => ub t)).trans ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ ((pos w).trans (ub w))
  exact Nat.cast_le.mpr ((card_le_card (show U.filter (· ∈ painted P w H) ⊆ painted P w H
    from fun t ht => (mem_filter.mp ht).2)).trans
      ((painted_bound _ _ _).trans (card_le_card sdiff_subset)))

end
end V6.DCount.Initial
