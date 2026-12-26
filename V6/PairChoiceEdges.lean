import V6.PairChoiceBase

/-! Two large families of admissible pairs. If a prescribed five-set does
not contain one available pair, disjoint pairs can use a point outside it. -/
namespace V6.Select
open Finset
variable {α : Type} [DecidableEq α]
    {N B D G : Finset α} {E F : Finset (Finset α)}

private def star (s : Finset α) (x : α) : Finset (Finset α) :=
  (s.erase x).image fun y => ({x,y} : Finset α)

private theorem star_size (s : Finset α) (x : α) :
    (star s x).card ≤ s.card := card_image_le.trans (card_le_card (erase_subset _ _))

private theorem star_lt {s : Finset α} {x : α} (hx : x ∈ s) :
    (star s x).card < s.card := by
  have h : (star s x).card ≤ (s.erase x).card := card_image_le
  have p := card_pos.mpr ⟨x,hx⟩
  rw [card_erase_of_mem hx] at h
  omega

private theorem star_mem {s e : Finset α} {x y : α} (he : e.card = 2)
    (hx : x ∈ e) (hy : y ∈ e) (hs : y ∈ s) (hne : y ≠ x) : e ∈ star s x := by
  refine mem_image.mpr ⟨y,mem_erase.mpr ⟨hne,hs⟩,?_⟩
  apply eq_of_subset_of_card_le
  · exact insert_subset hx (singleton_subset_iff.mpr hy)
  · exact (he.trans (card_pair hne.symm).symm).le

private theorem star_of_subset {s e : Finset α} {x : α} (he : e.card = 2)
    (hx : x ∈ e) (hs : e ⊆ s) : e ∈ star s x := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp he
  rcases mem_insert.mp hx with rfl|h
  · exact star_mem he (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
      (hs (mem_insert_of_mem (mem_singleton_self _))) ab.symm
  · obtain rfl := mem_singleton.mp h
    exact star_mem he (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
      (hs (mem_insert_self _ _)) ab

private theorem avoids_point (h : Flex N D E) (x : α) :
    ∃ e ∈ E, x ∉ e := by
  by_contra no
  have all (e) (he : e ∈ E) : x ∈ e := by
    by_contra nx
    exact no ⟨e,he,nx⟩
  have cov : E ⊆ star N x :=
    fun e he => star_of_subset (h.edges e he).2 (all e he) (h.edges e he).1
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < 5 by decide)
    (h.five.trans ((card_le_card h.sub).trans h.many)))
  exact Nat.not_le_of_lt (star_lt ((h.edges e he).1 (all e he)))
    (h.many.trans (card_le_card cov))

private theorem special_edge (h : Flex N D E) (hb : B.card ≤ 5)
    (hs : ∃ e ∈ E, ¬ e ⊆ B) :
    ∃ a b : α, ({a,b} : Finset α) ∈ E ∧ b ∉ B ∧
      ∃ R : Finset (Finset α), R.card ≤ 4 ∧
        ∀ f : Finset α, f.card = 2 → f ⊆ B → ¬ Disjoint ({a,b} : Finset α) f → f ∈ R := by
  obtain ⟨e,he,nb⟩ := hs
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp (h.edges e he).2
  have pick : ∃ a b : α, ({a,b} : Finset α) ∈ E ∧ b ∉ B := by
    by_cases hv : v ∈ B
    · have hu : u ∉ B := fun hu => nb (insert_subset hu (singleton_subset_iff.mpr hv))
      exact ⟨v,u,by rw [pair_comm]; exact he,hu⟩
    exact ⟨u,v,he,hv⟩
  obtain ⟨a,b,hab,hb'⟩ := pick
  have point (f : Finset α) (hf : f ⊆ B) (ht : ¬Disjoint ({a,b} : Finset α) f) : a ∈ f := by
    obtain ⟨z,hz,hm⟩ := not_disjoint_iff.mp ht
    rcases mem_insert.mp hz with rfl|hz'
    · exact hm
    exact (hb' (mem_singleton.mp hz' ▸ hf hm)).elim
  by_cases ha : a ∈ B
  · refine ⟨a,b,hab,hb',star B a,?_,fun f h₂ hf ht => star_of_subset h₂ (point f hf ht) hf⟩
    have lt := star_lt ha
    omega
  exact ⟨a,b,hab,hb',∅,by simp,fun f _ hf ht => (ha (hf (point f hf ht))).elim⟩

theorem outside_pairs (hn : 9 ≤ N.card) (h : Flex N D E) (g : Flex N G F)
    (hb : B.card ≤ 5) (hs : ∃ e ∈ E, ¬ e ⊆ B) :
    ∃ e ∈ E, ∃ f ∈ F, Disjoint e f ∧ ¬ e ∪ f ⊆ B := by
  obtain ⟨a,b,hab,hb',R,hR,aux⟩ := special_edge h hb hs
  obtain ⟨s,hs,na⟩ := avoids_point h a
  obtain ⟨t,ht,nb⟩ := avoids_point h b
  by_contra no
  have miss (e) (he : e ∈ E) (f) (hf : f ∈ F) (q : ¬ e ∪ f ⊆ B) : ¬ Disjoint e f :=
    fun d => no ⟨e,he,f,hf,d,q⟩
  have cover : F ⊆ R ∪ (star s a ∪ star t b) := by
    intro f hf
    have fc := (g.edges f hf).2
    have hit := miss _ hab f hf (fun sub => hb' (sub (mem_union_left _ (mem_insert_of_mem
      (mem_singleton_self _)))))
    by_cases hfB : f ⊆ B
    · exact mem_union_left _ (aux f fc hfB hit)
    apply mem_union_right
    obtain ⟨u,hu,uf⟩ := not_disjoint_iff.mp hit
    rcases mem_insert.mp hu with rfl|hu'
    · obtain ⟨y,ys,yf⟩ := not_disjoint_iff.mp
        (miss s hs f hf (fun sub => hfB (Subset.trans subset_union_right sub)))
      exact mem_union_left _ (star_mem fc uf yf ys (fun eq => na (eq ▸ ys)))
    · obtain rfl := mem_singleton.mp hu'
      obtain ⟨y,yt,yf⟩ := not_disjoint_iff.mp
        (miss t ht f hf (fun sub => hfB (Subset.trans subset_union_right sub)))
      exact mem_union_right _ (star_mem fc uf yf yt (fun eq => nb (eq ▸ yt)))
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have mid := card_union_le (star s a) (star t b)
  have sa := (star_size s a).trans (h.edges s hs).2.le
  have tb := (star_size t b).trans (h.edges t ht).2.le
  have lb := hn.trans g.many
  omega

theorem two_pairs (hn : 9 ≤ N.card) (h : Flex N D E) (g : Flex N G F) :
    ∃ e ∈ E, ∃ f ∈ F, Disjoint e f := by
  obtain ⟨e,he⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < 9 by decide) (hn.trans h.many))
  have neq : ¬ e ⊆ (∅ : Finset α) := by
    intro s
    have z := card_le_card s
    rw [(h.edges e he).2,card_empty] at z
    omega
  obtain ⟨a,ha,b,hb,hd,_⟩ := outside_pairs hn h g (by simp) ⟨e,he,neq⟩
  exact ⟨a,ha,b,hb,hd⟩

end V6.Select
