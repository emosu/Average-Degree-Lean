import V6.Retain

/-! Section 5. A discarded edge supplies its missing labels except for at
most eleven. For each test there is one set of at most six extra inside
colors that every successful table preparation must hit. -/
namespace V6.Row.Retain
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P B : Color V D} {x y z w t : V}
  {F I O S T Q : Finset (Fin D)} {a e β g d i : Fin D}

def protectedSet (F : Finset (Fin D)) (a e : Fin D) := insert e (insert a F)

theorem shield_iff : d ∈ shield F I O a e ↔ d ∈ protectedSet F a e ∨ d ∈ I ∪ O := by
  simp only [shield,protectedSet,mem_insert,mem_union]
  tauto

/-- The tests are now expressed entirely in the original coloring. -/
structure Blocked (P : Color V D) (x w t : V) (F : Finset (Fin D)) (a e g d : Fin D)
    (T : Finset (Fin D)) : Prop where
  inside : T ⊆ P.missing x
  small : T.card ≤ 6
  freeG : g ∉ T
  freeD : d ∉ T
  hit : ∀ i S, Test P x w t (protectedSet F a e) {a,e} g d i S → ¬ Disjoint S T

def nonflex (P : Color V D) (x w t : V) (F I O : Finset (Fin D)) (a e g : Fin D) :=
  (P.missing t \ shield F I O a e).filter fun d =>
    ¬ Flexible P x w t (shield F I O a e) (insert e (insert a I)) g d 4

private theorem enlarge_test (op : Admit P B x y z w a e F I O)
    (ng : g ∉ I ∪ O) (nd : d ∉ shield F I O a e)
    (test : Test P x w t (protectedSet F a e) {a,e} g d i S) (dis : Disjoint S I) :
    Test P x w t (shield F I O a e) (insert e (insert a I)) g d i S := by
  have fresh (j : Fin D) (js : j ∈ S) (jx : j ∈ P.missing x)
      (jf : j ∉ protectedSet F a e) : j ∉ shield F I O a e := by
    rw [shield_iff]
    exact not_or.mpr ⟨jf,fun m => (mem_union.mp m).elim (disjoint_left.mp dis js)
      (fun mo => disjoint_left.mp op.stage.outside mo jx)⟩
  have gf (m : g ∉ protectedSet F a e) : g ∉ shield F I O a e :=
    fun h => (shield_iff.mp h).elim m ng
  have first (m : i ∈ S) : Entry P x t (shield F I O a e) d i :=
    {test.first with fresh := nd, free := fresh i m test.first.inside test.first.free}
  rcases test.run with ⟨gk,si⟩|⟨gh,ga,si⟩|⟨gh,ga,j,ja,jf,ji,si,run⟩
  · refine ⟨test.edge,first (by simp [si]),test.diff,.inl ⟨?_,si⟩⟩
    simp only [mem_insert,mem_singleton] at gk ⊢
    tauto
  · exact ⟨test.edge,first (by simp [si]),test.diff,.inr (.inl ⟨gf gh,ga,si⟩)⟩
  · exact ⟨test.edge,first (by simp [si]),test.diff,.inr (.inr
      ⟨gf gh,ga,j,ja,fresh j (by simp [si]) ja jf,ji,si,run⟩)⟩

theorem blocked_of_nonflexible (op : Admit P B x y z w a e F I O) (ng : g ∉ I ∪ O)
    (nd : d ∉ shield F I O a e)
    (nf : ¬ Flexible P x w t (shield F I O a e) (insert e (insert a I)) g d 4) :
    ∃ T, Blocked P x w t F a e g d T := by
  unfold Flexible at nf
  push_neg at nf
  obtain ⟨C,ca,cs,cg,cd,stuck⟩ := nf
  refine ⟨I ∪ C,union_subset op.stage.inside ca,
    (card_union_le _ _).trans (Nat.add_le_add op.stage.ic cs),?_,?_,?_⟩
  · exact fun m => (mem_union.mp m).elim (fun mi => ng (mem_union_left O mi)) cg
  · exact fun m => (mem_union.mp m).elim
      (fun mi => nd (shield_iff.mpr (.inr (mem_union_left O mi)))) cd
  · intro i S test dis
    obtain ⟨si,sc⟩ := disjoint_union_right.mp dis
    exact stuck i S (enlarge_test op ng nd test si) sc

theorem mem_nonflex : d ∈ nonflex P x w t F I O a e g ↔
    (P.miss t d ∧ d ∉ shield F I O a e) ∧
    ¬ Flexible P x w t (shield F I O a e) (insert e (insert a I)) g d 4 := by
  simp only [nonflex,mem_filter,mem_sdiff,mem_missing]

theorem discard_cover (op : Admit P B x y z w a e F I O) (g : Fin D) :
    B.missing t ⊆ nonflex P x w t F I O a e g ∪
      (labels P B x w t F I O a e g ∪ (F ∪ O)) := by
  intro d dm
  by_cases p : d ∈ labels P B x w t F I O a e g ∪ (F ∪ O)
  · exact mem_union_right _ p
  obtain ⟨nl,nf,no⟩ := not_or.mp (mt mem_union.mpr p) |>.imp_right
    (fun n => not_or.mp (mt mem_union.mpr n))
  have miss := mem_missing.mp dm
  have nk : d ∉ insert e (insert a I) :=
    fun dk => nl (mem_labels.mpr (.inl ⟨dk,miss⟩))
  have nd : d ∉ shield F I O a e := by
    simp only [shield,mem_insert,mem_union,not_or] at nk ⊢
    exact ⟨nk.1,nk.2.1,nf,nk.2.2,no⟩
  have ns := not_or.mp (mt shield_iff.mpr nd)
  have m := (op.stage.off.miss ns.2).mp miss
  exact mem_union_left _ (mem_nonflex.mpr ⟨⟨m,nd⟩,fun f => nl (mem_labels.mpr (.inr f))⟩)

theorem Terminal.tests [Fintype V] (t₀ : Terminal P x y z w t F g)
    (r : Base P x y z w a e β F) (n : g ∉ retained P x y z w a e β F) :
    ∃ B I O, Admit P B x y z w a e F I O ∧ Padded P B x e β I O ∧ g ∉ I ∪ O ∧
      (P.missing t).card - 11 ≤ (nonflex P x w t F I O a e g).card := by
  obtain ⟨B,I,O,op,pd,ng,small⟩ := t₀.discarded n
  refine ⟨B,I,O,op,pd,ng,?_⟩
  have eq : (B.missing t).card = (P.missing t).card := by
    rw [missing_card,missing_card]
    rw [show B.adj t = P.adj t from funext fun v => propext (op.stage.off.adj t v)]
  have size := (card_le_card (discard_cover (t := t) op g)).trans (card_union_le _ _)
  have cost := (card_union_le (labels P B x w t F I O a e g) (F ∪ O)).trans
    (Nat.add_le_add small ((card_union_le _ _).trans (Nat.add_le_add r.forbid.2.2 op.stage.oc)))
  omega

def unpaid (P : Color V D) (t : V) (F Q : Finset (Fin D)) (a e β : Fin D) :=
  P.missing t \ insert β (protectedSet F a e ∪ Q)

theorem Selected.unpaid_count (s : Selected P x y z w a e β F Q)
    (r : Base P x y z w a e β F) (t : V) :
    (P.missing t).card - 7 ≤ (unpaid P t F Q a e β).card := by
  have c : (protectedSet F a e).card ≤ 4 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ r.forbid.2.2)))
  have h : (insert β (protectedSet F a e ∪ Q)).card ≤ 7 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add c s.size)))
  exact (Nat.sub_le_sub_left h _).trans (le_card_sdiff _ _)

end
end V6.Row.Retain