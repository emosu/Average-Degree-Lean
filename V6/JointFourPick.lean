import V6.JointFourChange

/-! Find two different supported target colors and a third spare, all
avoiding both move palettes, in either range of the construction. -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D : ℕ} {P : Color V D} {x y z w v t u : V}
    {i l k c δ ε : Fin D} {K H R S U : Finset (Fin D)} {E : Finset (V × V)}
variable {Q : Color V D} {fixed : Bool} {j n b : ℕ}

def Plenty (P : Color V D) (x t u : V) (δ ε : Fin D)
    (R K H : Finset (Fin D)) (fixed : Bool) (j n b : ℕ) : Prop :=
  let A := targets P x t δ R fixed j n
  let B := targets P x u ε R fixed j n
  if fixed = true then δ ∉ P.missing x ∧ ε ∉ P.missing x ∧ Disjoint R K ∧
    Disjoint R H ∧ 3 ≤ R.card ∧ 2 ≤ A.card ∧ 2 ≤ B.card
  else 2*b+5 ≤ A.card ∧ 2*b+5 ≤ B.card

private theorem room {A B : Finset (Fin D)} {m : ℕ} (small : m + B.card ≤ A.card) :
    m ≤ (A \ B).card := by
  have h : A ⊆ (A \ B) ∪ B := by
    intro v hv
    by_cases q : v ∈ B
    · exact mem_union_right _ q
    exact mem_union_left _ (mem_sdiff.mpr ⟨hv,q⟩)
  have := (card_le_card h).trans (card_union_le _ _)
  omega

theorem pick (sub : R ⊆ P.missing x) (sk : K.card ≤ b) (sh : H.card ≤ b)
    (plenty : Plenty P x t u δ ε R K H fixed j n b) (diff : δ ≠ ε) :
    ∃ i l k, i ∈ targets P x t δ R fixed j n ∧ l ∈ targets P x u ε R fixed j n ∧
      k ∈ R ∧ i ≠ l ∧ i ≠ k ∧ l ≠ k ∧
      Disjoint ({i,δ} : Finset (Fin D)) {l,ε} ∧
      i ∉ K ∪ H ∧ l ∉ K ∪ H ∧ k ∉ K ∪ H := by
  let A := targets P x t δ R fixed j n
  let B := targets P x u ε R fixed j n
  let X := A \ insert ε (K ∪ H)
  let Z := B \ insert δ (K ∪ H)
  let W := R \ (K ∪ H)
  have ar : A ⊆ R := filter_subset _ _
  have br : B ⊆ R := filter_subset _ _
  have cnt : 2 ≤ X.card ∧ 2 ≤ Z.card ∧ 3 ≤ W.card := by
    unfold Plenty at plenty
    dsimp only at plenty
    by_cases f : fixed=true
    · obtain ⟨d₀,e₀,dk,dh,sz,sa,sb⟩ := (if_pos f).mp plenty
      have ra {v} (hv : v ∈ R) : v ∉ K ∪ H :=
        fun q => (mem_union.mp q).elim (disjoint_left.mp dk hv) (disjoint_left.mp dh hv)
      refine ⟨sa.trans (card_le_card ?_),sb.trans (card_le_card ?_),sz.trans (card_le_card ?_)⟩
      · exact fun v hv => mem_sdiff.mpr ⟨hv,fun he => (mem_insert.mp he).elim
          (fun eq => e₀ (eq ▸ sub (ar hv))) (ra (ar hv))⟩
      · exact fun v hv => mem_sdiff.mpr ⟨hv,fun he => (mem_insert.mp he).elim
          (fun eq => d₀ (eq ▸ sub (br hv))) (ra (br hv))⟩
      exact fun v hv => mem_sdiff.mpr ⟨hv,ra hv⟩
    have large : 2*b+5 ≤ A.card ∧ 2*b+5 ≤ B.card := (if_neg f).mp plenty
    have a := card_le_card ar
    have k := card_union_le K H
    have d := card_insert_le δ (K ∪ H)
    have e := card_insert_le ε (K ∪ H)
    exact ⟨room (by omega),room (by omega),room (by omega)⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (Z \ {i}).card from
    room (m:=1) (by rw [card_singleton]; omega))
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (W \ {i,l}).card from
    room (m:=1) (by have := card_insert_le i ({l} : Finset (Fin D)); rw [card_singleton] at this; omega))
  obtain ⟨hi,ni⟩ := mem_sdiff.mp hi
  obtain ⟨hl,li⟩ := mem_sdiff.mp hl
  obtain ⟨hl,nl⟩ := mem_sdiff.mp hl
  obtain ⟨hk,nk⟩ := mem_sdiff.mp hk
  obtain ⟨hk,bk⟩ := mem_sdiff.mp hk
  simp only [mem_insert,mem_singleton,not_or] at ni nl nk li
  exact ⟨i,l,k,hi,hl,hk,Ne.symm li,Ne.symm nk.1,Ne.symm nk.2,
    by simp [li,nl.1,Ne.symm ni.1,Ne.symm diff],ni.2,nl.2,bk⟩

end
end V6.Joint
