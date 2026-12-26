import V6.InitialRow
import V6.RetainDiscard

/-! Section 5. Failure of the full preparation in the two initial rows
and at terminals equal to the other end of the blank. -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset Row Row.Retain
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a g d i : Fin D} {K H F S J : Finset (Fin D)}

theorem no_initial_full (h : P.Blank x y) (he : P.miss y e) (eh : e ∈ H)
    (tx : t ≠ x) (wt : P.edge w t g) (ng : g ∉ H) (kh : K ⊆ H)
    (init : w = x ∨ w = y ∨ t = y) : ¬ Full P x w t H K S J := by
  rintro ⟨Q,st,⟨c,hc,ec⟩,m,sm,mm⟩
  have avoid {r} (hr : r ∈ H) : r ∉ S ∪ J := disjoint_right.mp st.sep hr
  have sc : c ∈ S := by
    apply (mem_union.mp hc).resolve_left
    intro ck
    have edge := (st.off.keep _ _ _ (avoid (kh ck))).mp ec
    exact ng (P.uniq edge wt ▸ kh ck)
  have miss {r} (sr : r ∈ S) : Q.miss x r := by
    rintro ⟨u,eu⟩
    exact mem_missing.mp (st.inside sr) ⟨u,(st.off.star u r).mp eu⟩
  have b := h.transfer st.off.adj
  rcases init with rfl|rfl|rfl
  · exact miss sc ⟨t,ec⟩
  · have me := (st.off.miss (avoid eh)).mpr he
    exact tx ((reach_start.extend (miss sc) ec).same reach_start b.block b.ne b.empty
      mm (miss sm) me)
  · exact b.block.disj b.ne b.empty (miss sm) mm

theorem initial_blocked (h : P.Blank x y) (he : P.miss y e)
    (tx : t ≠ x) (wt : P.edge w t g) (ng : g ∉ protectedSet F a e)
    (init : w = x ∨ w = y ∨ t = y) (d : Fin D) :
    Blocked P x w t F a e g d ∅ := by
  refine ⟨empty_subset _,by simp,not_mem_empty _,not_mem_empty _,?_⟩
  intro i U test _
  have sub : ({a,e} : Finset (Fin D)) ⊆ protectedSet F a e := by
    simp [protectedSet,insert_subset_iff]
  obtain ⟨J,_,full⟩ := test.full sub
  exact no_initial_full h he (by simp [protectedSet]) tx wt ng sub init full

theorem initial_tests (f : Frame G P x y) (he : P.miss y e)
    (ea : P.edge y z a) (hw : w ∈ G.N z) (ht : t ∈ cells G P x y z w a e F)
    (init : w = x ∨ w = y ∨ t = y) :
    ∃ g, P.edge w t g ∧ g ∉ protectedSet F a e ∧ ∀ d, Blocked P x w t F a e g d ∅ := by
  obtain ⟨tx,tz,g,wt,nf,wx⟩ := (mem_filter.mp ht).2
  have ng : g ∉ protectedSet F a e := by
    simp only [protectedSet,mem_insert,not_or]
    rcases init with rfl|rfl|rfl
    · exact ⟨(wx rfl).2.2,(wx rfl).2.1,nf⟩
    · refine ⟨fun eq => he ⟨t,eq ▸ wt⟩,fun eq => tz (P.det (eq ▸ wt) ea),nf⟩
    · refine ⟨fun eq => he ⟨w,eq ▸ P.symm wt⟩,?_,nf⟩
      intro eq
      have wz : w = z := P.det (eq ▸ P.symm wt) ea
      exact G.loop (wz ▸ mem_N.mp hw)
  exact ⟨g,wt,ng,initial_blocked f.B he tx wt ng init⟩

theorem initial_count (f : Frame G P x y) (hw : UniformWitness P x y a e F) (t : V) :
    G.p D t - 4 ≤ (P.missing t \ protectedSet F a e).card := by
  have sub : univ.filter (P.adj t) ⊆ G.N t := fun _ hv =>
    mem_N.mpr ((f.E _ _).mp (.inl (mem_filter.mp hv).2))
  have b : G.p D t ≤ (P.missing t).card := by
    rw [Graph.p,Graph.deg,missing_card]
    exact Nat.sub_le_sub_left (card_le_card sub) _
  have cap : F.card ≤ 2 := by
    rcases hw with ⟨_,rfl⟩|⟨_,_,_,cap,_⟩
    · simp
    · exact cap
  have small : (protectedSet F a e).card ≤ 4 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ cap)))
  exact ((Nat.sub_le_sub_right b _).trans (Nat.sub_le_sub_left small _)).trans (le_card_sdiff _ _)

end
end V6.DCount.Initial