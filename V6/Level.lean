import V6.Forced

/-!
The success test at a fixed level in Section 6. This file constructs the
failure set and the associated witnessing colors. It works at every natural
level j and in both ranges, including level zero.
-/
namespace V6.Color
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y z v : V}
  {a η ξ : Fin D} {A I F : Finset (Fin D)} {fixed : Bool} {j : ℕ}

/-- A move to the neighbor assigned color a, subject to the level bounds,
the reserve A ∖ I, and the additional forbidden set F. Both a and η are
included in the palette as in Section 2. -/
def levelMove (P : Color V D) (x y : V) (a η : Fin D) (fixed : Bool)
    (A I : Finset (Fin D)) (j : ℕ) (F : Finset (Fin D)) : Prop :=
  ∃ v, P.edge x v a ∧ ∃ K : Finset (Fin D),
    a ∈ K ∧ η ∈ K ∧ Disjoint K ((A \ I) ∪ F) ∧
    (K \ A).card ≤ 11 + 2*j ∧ (fixed = false → (K ∩ A).card ≤ 8 + j) ∧
    P.Moves x y v Kᶜ

def required (P : Color V D) (x z : V) (a η : Fin D) (fixed : Bool)
    (A I : Finset (Fin D)) (ξ : Fin D) : Prop :=
  ξ ≠ a ∧ ξ ≠ η ∧ (fixed = true → ξ ∉ A ∧
    (P.sees z ξ ∨ (P.miss z ξ ∧ ∀ i ∈ I, P.record x i ξ = some z)))

def success (P : Color V D) (x y z : V) (a η : Fin D) (fixed : Bool)
    (A I : Finset (Fin D)) (j : ℕ) : Prop :=
  P.levelMove x y a η fixed A I j ∅ ∧
  ∀ ξ, P.required x z a η fixed A I ξ → P.levelMove x y a η fixed A I j {ξ}

/-- Witness selection includes the no-move case and the marked case.
When a move exists there is exactly one selected witness. -/
def witness (P : Color V D) (x y z : V) (a η : Fin D) (fixed : Bool)
    (A I : Finset (Fin D)) (j : ℕ) (F : Finset (Fin D)) : Prop :=
  (¬ P.levelMove x y a η fixed A I j ∅ ∧ F = ∅) ∨
  (P.levelMove x y a η fixed A I j ∅ ∧ ∃ ξ, F = {ξ} ∧
    P.required x z a η fixed A I ξ ∧ ¬ P.levelMove x y a η fixed A I j {ξ})

theorem tiny_level (h : Blank P x y) (ha : A = P.missing x) (he : P.miss y η)
    (e : P.edge x v a) (na : a ∉ F) (ne : η ∉ F)
    (ht : P.Tiny x y v ((A \ I) ∪ F)) (fixed : Bool) (j : ℕ) :
    P.levelMove x y a η fixed A I j F := by
  obtain ⟨K,dis,sz,_,Q,hq,hb,hc⟩ := ht
  let B := insert a (insert η K)
  have xa : a ∉ A := by rw [ha,mem_missing]; exact fun m => m ⟨_,e⟩
  have xe : η ∉ A := by
    rw [ha,mem_missing]
    exact fun m => h.block.disj h.ne h.empty m he
  have bd : Disjoint B ((A \ I) ∪ F) := by
    simp [B,na,ne,xa,xe]
    exact disjoint_union_right.mp dis
  have size : B.card ≤ 6 := by
    have g := card_insert_le η K
    have f := card_insert_le a (insert η K)
    unfold B
    omega
  refine ⟨v,e,B,mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),bd,
    (card_le_card sdiff_subset).trans (size.trans (by omega)),
    fun _ => (card_le_card inter_subset_left).trans (size.trans (by omega)),
    Q,hq,hb,?_⟩
  intro r s i hi
  exact hc r s i (mem_compl.mpr fun hm => (mem_compl.mp hi)
    (mem_insert_of_mem (mem_insert_of_mem hm)))

theorem choose_witness (hs : ¬ P.success x y z a η fixed A I j) :
    ∃ F, P.witness x y z a η fixed A I j F := by
  by_cases hm : P.levelMove x y a η fixed A I j ∅
  · have he : ¬ ∀ ξ, P.required x z a η fixed A I ξ →
        P.levelMove x y a η fixed A I j {ξ} := fun hh => hs ⟨hm,hh⟩
    push_neg at he
    obtain ⟨r,hr,hn⟩ := he
    exact ⟨{r},.inr ⟨hm,r,rfl,hr,hn⟩⟩
  exact ⟨∅,.inl ⟨hm,rfl⟩⟩

variable [Fintype V]

/-- Z excludes the marks in the fixed case and includes them otherwise. -/
def failures (P : Color V D) (x y : V) (η : Fin D) (fixed : Bool)
    (A I : Finset (Fin D)) (j : ℕ) : Finset V :=
  univ.filter fun z => ∃ a, P.edge y z a ∧ ¬ P.success x y z a η fixed A I j ∧
    (fixed = false ∨ a ∉ A)

theorem marks_subset_failures (P : Color V D) (x y : V) (η : Fin D)
    (A I : Finset (Fin D)) (j : ℕ) :
    P.marks x y ⊆ P.failures x y η false A I j := by
  intro z hz
  obtain ⟨a,hm,e⟩ := (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨mem_univ _,a,e,?_,.inl rfl⟩
  rintro ⟨⟨v,hv,_⟩,_⟩
  exact hm ⟨v,hv⟩

theorem level_fails (h : Blank P x y) (ha : A = P.missing x) (hi : I ⊆ A)
    (hu : fixed = false → I = A) (he : P.miss y η) (j : ℕ) :
    ∃ W : V → Finset (Fin D),
      Fails P x y η fixed A I (P.failures x y η fixed A I j) W ∧
      ∀ z ∈ P.failures x y η fixed A I j, ∀ a, P.edge y z a →
        P.witness x y z a η fixed A I j (W z) := by
  let Z := P.failures x y η fixed A I j
  have sel (z : V) : ∃ F, z ∈ Z → ∀ a, P.edge y z a → P.witness x y z a η fixed A I j F := by
    by_cases hz : z ∈ Z
    · obtain ⟨a,e,g,_⟩ := (mem_filter.mp hz).2
      obtain ⟨F,hF⟩ := choose_witness g
      refine ⟨F,fun _ i ei => ?_⟩
      exact P.uniq e ei ▸ hF
    exact ⟨∅,fun h' => (hz h').elim⟩
  let W := fun z => (sel z).choose
  have hw (z) (hz : z ∈ Z) := (sel z).choose_spec hz
  refine ⟨W,⟨h,ha,hi,hu,he,?_,?_⟩,hw⟩
  · intro z hz
    obtain ⟨a,e,_⟩ := (mem_filter.mp hz).2
    change (sel z).choose.card ≤ 1
    rcases hw z hz a e with ⟨_,eq⟩ | ⟨_,ξ,eq,_⟩ <;> simp [eq]
  intro z hz
  obtain ⟨a,e,_,hg⟩ := (mem_filter.mp hz).2
  have hwz : P.witness x y z a η fixed A I j (W z) := hw z hz a e
  rcases hwz with ⟨no,eq⟩|⟨⟨u,eu,_⟩,ξ,eq,hr,no⟩
  · refine ⟨a,e,by simp [eq],by simp [eq],?_,?_,by simp [eq]⟩
    · intro hm
      exact ⟨eq,hg.resolve_right (fun g => g (ha.symm ▸ mem_missing.mpr hm))⟩
    · rw [eq]
      exact fun v ev ht => no (tiny_level h ha he ev (by simp) (by simp) ht fixed j)
  · obtain ⟨na,ne,req⟩ := hr
    have n₁ : a ∉ ({ξ} : Finset (Fin D)) := by simpa using Ne.symm na
    have n₂ : η ∉ ({ξ} : Finset (Fin D)) := by simpa using Ne.symm ne
    refine ⟨a,e,eq.symm ▸ n₁,eq.symm ▸ n₂,fun m => (m ⟨u,eu⟩).elim,?_,?_⟩
    · rw [eq]
      exact fun v ev ht => no (tiny_level h ha he ev n₁ n₂ ht fixed j)
    · intro fix r hξ
      rw [eq,mem_singleton] at hξ
      subst r
      exact ⟨(req fix).1,fun m => ((req fix).2.resolve_left m).2⟩

end
end V6.Color
