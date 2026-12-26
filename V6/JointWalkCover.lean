import V6.JointAt
import V6.JointNonLocal
import V6.JointPaletteBill
import V6.JointEdgeSumLayer
import V6.InitialNumericGraph
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}
variable {δ : Fin D} {C H : Finset (Fin D)} {l n r b N : ℕ}
variable {X : Finset V} {h M : ℕ}

set_option maxHeartbeats 1300000

theorem cover_terminal (f : Frame G P x y) (room : Room P x I R fixed l b r n)
    (sup : ∀ c ∈ C, Supply P x y c R fixed j n r)
    (p : Plan P x y e fixed I l X)
    (hv : v ∈ primed G P x y e fixed I l) (tx : t ≠ x)
    (vt : P.edge v t c) (gone : c ∉ dropColors P x e fixed)
    (unpaid : nonLocal G P x y e fixed I l v t ≠ L₀ G D t) :
    G.p D t ≤ (unc P x t C R).card + (P.missing t ∩ p.omit v c).card +
      (if regular P x y v fixed I l c then (counts P x t e R fixed (p.H v c) C).card else 0) := by
  obtain ⟨a,xv⟩ := primed_edge hv
  let S := if regular P x y v fixed I l c then counts P x t e R fixed (p.H v c) C else ∅
  have sub : P.missing t ⊆ unc P x t C R ∪ (P.missing t ∩ p.omit v c) ∪ S := by
    intro d md
    by_cases hu : d ∈ unc P x t C R
    · exact mem_union_left _ (mem_union_left _ hu)
    by_cases ho : d ∈ p.omit v c
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨md, ho⟩))
    simp only [Plan.omit, mem_union, not_or] at ho
    by_cases reg : regular P x y v fixed I l c
    · rw [if_pos reg] at ho
      have ne : d ≠ e := by
        rintro rfl
        exact ho.1 (by cases fixed <;> simp [dropColors])
      have out : fixed = true → d ∉ P.missing x := by
        rintro rfl ha
        exact ho.1 (by simp [dropColors,ha])
      exact mem_union_right _ (show d ∈ S by
        rw [show S = _ from if_pos reg]
        exact (label_cases (C:=C) (R:=R) (mem_missing.mp md) ne ho.2 out).resolve_right hu)
    · rw [if_neg reg, DCount.Initial.edgeLabel_eq xv] at ho
      have free : d ∉ insert a (dropColors P x e fixed) := by
        simp only [mem_singleton] at ho
        simpa only [mem_insert,not_or] using And.intro ho.2 ho.1
      exact (unpaid (nonLocal_eq f room sup hv tx xv vt gone reg (mem_missing.mp md) free hu)).elim
  refine (deficit f t).trans ((card_le_card sub).trans ((card_union_le _ _).trans ?_))
  have cs : S.card = (if regular P x y v fixed I l c then
      (counts P x t e R fixed (p.H v c) C).card else 0) := by
    unfold S
    split <;> simp
  rw [cs]
  exact Nat.add_le_add_right (card_union_le _ _) _

end
end V6.Joint
