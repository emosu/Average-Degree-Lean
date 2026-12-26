import V6.JointLayer

/-! Each outside label absent from the previous layer and ineligible
for the current step determines its terminal. Thus there is a single
budget for all such labels at the neighbors of any fixed destination. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
    {x y t v : V} {e c δ : Fin D} {I R C K : Finset (Fin D)}
    {H : V → Fin D → Finset (Fin D)} {p q : V × V} {fixed : Bool} {j n b r l M : ℕ}

variable {g : ℝ}

def unc (P : Color V D) (x t : V) (C R : Finset (Fin D)) :=
  (P.missing t).filter fun d => d ∉ P.missing x ∧ ¬ eligible P x t d R ∧ d ∉ C

theorem unc_total (h : G.Critical D) (f : Frame G P x y)
    (dis : Disjoint C (P.missing x)) (hr : 0 < R.card) (T : Finset V) :
    (∑ t ∈ T, (unc P x t C R).card) + C.card ≤ G.deg x := by
  have pair : Set.PairwiseDisjoint (↑T : Set V) (fun t => unc P x t C R) := by
    intro t _ u _ ne
    exact disjoint_left.mpr fun _ ht hu => ne (determined hr
      (mem_filter.mp ht).2.2.1 (mem_filter.mp hu).2.2.1)
  have sub : T.biUnion (fun t => unc P x t C R) ⊆ (P.missing x ∪ C)ᶜ := by
    intro d hd
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hd
    obtain ⟨_,dx,_,dc⟩ := mem_filter.mp ht
    exact mem_compl.mpr fun q => (mem_union.mp q).elim dx dc
  have s := card_le_card sub
  have bound := card_le_univ (P.missing x ∪ C)
  rw [card_biUnion pair,card_compl,Fintype.card_fin] at s
  rw [Fintype.card_fin] at bound
  rw [card_union_of_disjoint dis.symm,missing_card_start f.B.empty
    ((f.deg x).le.trans (h.cap x)),f.deg] at s bound
  omega

theorem unc_sum (h : G.Critical D) (f : Frame G P x y)
    (dis : Disjoint C (P.missing x)) (hr : 0 < R.card) (X : Finset V) :
    (∑ v ∈ X, ∑ t ∈ (G.N v).erase x, (unc P x t C R).card) ≤ X.card*(G.deg x-C.card) := by
  calc
    _ ≤ ∑ _v ∈ X, (G.deg x-C.card) := by
      refine sum_le_sum fun v _ => ?_
      have := unc_total h f dis hr ((G.N v).erase x)
      omega
    _ = _ := by simp

theorem unc_sum_real (h : G.Critical D) (f : Frame G P x y)
    (dis : Disjoint C (P.missing x)) (hr : 0 < R.card) (X : Finset V) (hg : 0 ≤ g) :
    (∑ v ∈ X, ∑ t ∈ (G.N v).erase x, g*(unc P x t C R).card) ≤
      g*X.card*((G.deg x:ℝ)-C.card) := by
  have sub : C.card ≤ G.deg x := (Nat.le_add_left _ _).trans (unc_total h f dis hr ∅)
  have bound := Nat.cast_le (α:=ℝ) |>.mpr (unc_sum h f dis hr X)
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_sub sub] at bound
  simp only [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left bound hg

theorem label_cases (miss : P.miss t δ) (ne : δ ≠ e) (free : δ ∉ K)
    (out : fixed = true → δ ∉ P.missing x) :
    δ ∈ counts P x t e R fixed K C ∨ δ ∈ unc P x t C R := by
  have m := mem_missing.mpr miss
  by_cases q : δ ∈ P.missing x ∨ eligible P x t δ R ∨ δ ∈ C
  · exact .inl (mem_filter.mpr ⟨m,ne,free,out,q⟩)
  exact .inr (mem_filter.mpr ⟨m,by tauto⟩)

end
end V6.Joint
