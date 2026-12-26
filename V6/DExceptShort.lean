import V6.DExceptLong

/-! The actual palette of a short reassignment has at most one inside
color and at most one outside color besides the two fixed colors. -/
namespace V6.DCount
open Color Row Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
    {x y z v t : V} {a η i m c d g : Fin D} {j : ℕ} {H K F : Finset (Fin D)}

def Slim (P : Color V D) (x : V) (a η : Fin D) (K : Finset (Fin D)) :=
  (K ∩ P.missing x).card ≤ 1 ∧ (K \ insert η (insert a (P.missing x))).card ≤ 1

def ShortRule (P : Color V D) (x y v : V) (a η : Fin D) :=
  ∀ F : Finset (Fin D), a ∉ F → η ∉ F → F.card ≤ 2 → (F ∩ P.missing x).card ≤ 1 →
    ∃ K : Finset (Fin D), Disjoint K F ∧ Slim P x a η K ∧ P.Moves x y v Kᶜ

omit [Fintype V] in
private theorem direct_rule (h : P.Blank x y) (hv : P.edge x v a) (ma : P.miss y a) :
    ShortRule P x y v a η := by
  intro F fa _ _ _
  exact ⟨{a},by simp [fa],⟨(card_le_card inter_subset_left).trans (by simp),
    (card_le_card sdiff_subset).trans (by simp)⟩,direct h hv ma⟩

omit [Fintype V] in
private theorem free_rule (h : P.Blank x y) (ha : P.edge y z a) (hv : P.edge x v a)
    (my : P.miss y η) (suc : ShortSuccess P x z a η) :
    ShortRule P x y v a η := by
  intro F fa fe size fi
  have ae : a ≠ η := by rintro rfl; exact my ⟨_,ha⟩
  have na : a ∉ P.missing x := fun t => mem_missing.mp t ⟨_,hv⟩
  have ne : η ∉ P.missing x := fun t => h.block.disj h.ne h.empty (mem_missing.mp t) my
  rcases suc F fa fe size fi with mz | ⟨i,hi,ia,fi,b,nb,ba,fb,s⟩
  · have oo : Off P P x {a,η} := ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    refine ⟨{a,η},by simp [fa,fe],⟨?_,?_⟩,
      off_transfer h.ne h.empty ha hv ae oo ha my mz (by simp) (by simp)⟩
    · have ht : Disjoint ({a,η} : Finset _) (P.missing x) := by simp [na,ne]
      simp [disjoint_iff_inter_eq_empty.mp ht]
    · have sub : ({a,η} : Finset _) ⊆ insert η (insert a (P.missing x)) := by
        intro c hc
        rcases mem_insert.mp hc with rfl|hc
        · simp
        · rw [mem_singleton.mp hc]; simp
      simp [sdiff_eq_empty_iff_subset.mpr sub]
  let K : Finset (Fin D) := {a,η,b,i}
  have nb' : b ∉ P.missing x := fun t => nb (mem_missing.mp t)
  have ca : (K ∩ P.missing x).card ≤ 1 := by
    suffices K ∩ P.missing x ⊆ {i} from (card_le_card this).trans (by simp)
    intro j hj
    obtain ⟨e,f⟩ := mem_inter.mp hj
    simp only [K,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl <;> first | contradiction | simp
  have cb : (K \ insert η (insert a (P.missing x))).card ≤ 1 := by
    suffices K \ insert η (insert a (P.missing x)) ⊆ {b} from (card_le_card this).trans (by simp)
    intro j hj
    obtain ⟨e,f⟩ := mem_sdiff.mp hj
    simp only [K,mem_insert,mem_singleton] at e
    have im := mem_missing.mpr hi
    simp only [mem_insert,not_or] at f
    rcases e with rfl|rfl|rfl|rfl <;> simp_all
  refine ⟨K,by simp [K,fa,fe,fb,fi],⟨ca,cb⟩,?_⟩
  have oo : Off P (P.sweep x i b) x K := Off.sweep P x (by simp [K]) (by simp [K])
  have ha' : (P.sweep x i b).edge y z a := (sweep_fixed ia.symm ba.symm).mpr ha
  have my' : (P.sweep x i b).miss y η := (sweep_at_y h.block h.ne h.empty hi).mpr my
  rcases s with s|⟨c,hc,ca,_,s⟩
  · exact off_transfer h.ne h.empty ha hv ae oo ha' my' s (by simp [K]) (by simp [K])
  have ck : c ∈ K := by rcases hc with rfl|rfl <;> simp [K]
  have gg := oo.join (Off.sweep _ _ (i := i) (by simp [K] : i ∈ K) ck)
  rw [union_idempotent] at gg
  have bb := h.transfer oo.adj
  exact off_transfer h.ne h.empty ha hv ae gg ((sweep_fixed ia.symm ca.symm).mpr ha')
    ((sweep_at_y bb.block bb.ne bb.empty (sweep_at_x.mpr hi)).mpr my') s
    (by simp [K]) (by simp [K])


theorem short_rule (h : P.Blank x y) (he : P.miss y η) (hv : v ∈ shortV P x y η) :
    ∃ a, P.edge x v a ∧ ShortRule P x y v a η := by
  obtain ⟨a,ev,m⟩ := (mem_filter.mp hv).2
  refine ⟨a,ev,?_⟩
  rcases m with ma | ⟨z,ez,s⟩
  · exact direct_rule h ev ma
  · exact free_rule h ez ev he s

end
end V6.DCount
