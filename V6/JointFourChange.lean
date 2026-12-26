import V6.JointFourEdges
import V6.JointOffer

/-! Two disjoint changes of missing colors can be combined without losing
a move whose palette avoids both changes. -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D : ℕ} {P : Color V D} {x y z w v t u : V}
    {i l k c δ ε : Fin D} {K H R S U : Finset (Fin D)} {E : Finset (V × V)}
variable {Q : Color V D} {fixed : Bool} {j n b : ℕ}

theorem move_transfer (mv : P.Moves x y v Kᶜ) (off : Row.Off P Q x H)
    (dj : Disjoint K H) : Q.Moves x y v Kᶜ := by
  obtain ⟨R,eq,no,ag⟩ := mv
  have same : SamePart Kᶜ Q P := by
    intro a b
    constructor
    · rintro ⟨u,hu,eu⟩
      obtain ⟨m,em⟩ := (off.adj a b).mp ⟨_,eu⟩
      refine ⟨m,mem_compl.mpr fun hk => ?_,em⟩
      have h := Q.uniq eu ((off.keep a b m (disjoint_left.mp dj hk)).mpr em)
      exact mem_compl.mp hu (h.symm ▸ hk)
    · rintro ⟨u,hu,eu⟩
      obtain ⟨m,em⟩ := (off.adj a b).mpr ⟨_,eu⟩
      refine ⟨m,mem_compl.mpr fun hk => ?_,em⟩
      have h := P.uniq eu ((off.keep a b m (disjoint_left.mp dj hk)).mp em)
      exact mem_compl.mp hu (h.symm ▸ hk)
  obtain ⟨T,st,ag'⟩ := splice (same.trans ag.support)
  refine ⟨T,fun a b => ?_,fun z => no ((st x v).mp z),ag'.symm⟩
  have eq' : T.aug x v a b ↔ R.aug x v a b := by simp only [aug,st]
  exact eq'.trans ((eq a b).trans (by simp only [aug,off.adj]))

structure Changes (P Q₁ Q₂ Q : Color V D) (x t u : V) (δ i ε l : Fin D)
    (fixed : Bool) (j : ℕ) (U J₁ J₂ : Finset (Fin D)) : Prop where
  avoid : Disjoint U (J₁ ∪ J₂)
  small₁ : J₁.card ≤ j
  small₂ : J₂.card ≤ j
  outside : fixed = true → ∀ c ∈ J₁ ∪ J₂, c ∉ P.missing x
  separate : Disjoint (insert i (insert δ J₁)) (insert l (insert ε J₂))
  first : Row.Off P Q₁ x (insert i (insert δ J₁))
  second : Row.Off P Q₂ x (insert l (insert ε J₂))
  firstThen : Row.Off Q₁ Q x (insert l (insert ε J₂))
  secondThen : Row.Off Q₂ Q x (insert i (insert δ J₁))
  miss₁ : Q₁.miss t i
  miss₂ : Q₂.miss u l
  both : Q.miss t i ∧ Q.miss u l

theorem offer_two (o1 : Offer P x t δ i fixed j n) (o2 : Offer P x u ε l fixed j n)
    (dj : Disjoint ({i,δ} : Finset (Fin D)) {l,ε}) (U : Finset (Fin D))
    (size : U.card+j+4 ≤ n) :
    ∃ Q₁ Q₂ Q J₁ J₂, Changes P Q₁ Q₂ Q x t u δ i ε l fixed j U J₁ J₂ := by
  let B := insert i (insert δ (insert l (insert ε U)))
  have sb : B.card ≤ U.card + 4 := by
    have a := card_insert_le ε U
    have b := card_insert_le l (insert ε U)
    have c := card_insert_le δ (insert l (insert ε U))
    have d := card_insert_le i (insert δ (insert l (insert ε U)))
    unfold B
    omega
  obtain ⟨Q₁,J₁,d₁,s₁,a₁,f₁,m₁⟩ := o1 B (by omega)
  obtain ⟨Q₂,J₂,d₂,s₂,a₂,f₂,m₂⟩ := o2 (B ∪ J₁) ((card_union_le _ _).trans (by omega))
  have sep : Disjoint (insert i (insert δ J₁)) (insert l (insert ε J₂)) := by
    have a : Disjoint ({i,δ} : Finset (Fin D)) J₂ :=
      disjoint_left.mpr fun z hz => disjoint_left.mp d₂ (mem_union_left _
        (by simp only [B,mem_insert,mem_singleton] at hz ⊢; tauto))
    have b : Disjoint J₁ ({l,ε} : Finset (Fin D)) :=
      disjoint_right.mpr fun z hz => disjoint_left.mp d₁
        (by simp only [B,mem_insert,mem_singleton] at hz ⊢; tauto)
    have c : Disjoint J₁ J₂ := disjoint_left.mpr fun z hz => disjoint_left.mp d₂ (mem_union_right _ hz)
    simpa [insert_union] using
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨dj,a⟩,disjoint_union_right.mpr ⟨b,c⟩⟩
  obtain ⟨Q,st,nd⟩ := f₁.patch f₂ sep
  refine ⟨Q₁,Q₂,Q,J₁,J₂,?_,s₁,s₂,?_,sep,f₁,f₂,st,nd,m₁,m₂,
    (st.miss (disjoint_left.mp sep (mem_insert_self _ _))).mpr m₁,
    (nd.miss (disjoint_right.mp sep (mem_insert_self _ _))).mpr m₂⟩
  · apply disjoint_left.mpr
    intro z hz h
    have u : z ∈ B := by simp [B,hz]
    exact (mem_union.mp h).elim (disjoint_left.mp d₁ u)
      (disjoint_left.mp d₂ (mem_union_left _ u))
  · intro f z hz
    exact (mem_union.mp hz).elim (a₁ f z) (a₂ f z)

end
end V6.Joint
