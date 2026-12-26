import V6.DExceptShort

/-! For each admissible forbidden set choose one allowed palette.
The first inside or extra outside label hit by it is then determined. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y v : V}
  {a e c d g i : Fin D} {H F : Finset (Fin D)}

private def pick (e : Fin D) (S : Finset (Fin D)) : Fin D :=
  if h : S.Nonempty then h.choose else e

private theorem picked {S : Finset (Fin D)} (e : Fin D) (hs : S.card ≤ 1)
    (hi : i ∈ S) : i = pick e S := by
  have h : S.Nonempty := ⟨i,hi⟩
  rw [pick,dif_pos h]
  exact card_le_one.mp hs _ hi _ h.choose_spec

def Hits (P : Color V D) (x y v : V) (a e : Fin D)
    (I O : Finset (Fin D) → Fin D) :=
  ∀ S : Finset (Fin D), a ∉ S → e ∉ S → ¬ Can P x y v 1 S →
    ∀ F ⊆ S, F.card ≤ 2 → (F ∩ P.missing x).card ≤ 1 →
      ∃ c ∈ S, c ∉ F ∧ (c ∈ P.missing x → c = I F) ∧ (c ∉ P.missing x → c = O F)

theorem hits_rule (ev : P.edge x v a) (m : ShortRule P x y v a e) :
    ∃ I O, Hits P x y v a e I O := by
  let A := P.missing x
  let B := insert e (insert a A)
  have sel (F : Finset (Fin D)) :
      ∃ K, a ∉ F → e ∉ F → F.card ≤ 2 → (F ∩ A).card ≤ 1 →
        Disjoint K F ∧ Slim P x a e K ∧ P.Moves x y v Kᶜ := by
    by_cases good : a ∉ F ∧ e ∉ F ∧ F.card ≤ 2 ∧ (F ∩ A).card ≤ 1
    · obtain ⟨K,hK⟩ := m F good.1 good.2.1 good.2.2.1 good.2.2.2
      exact ⟨K,fun _ _ _ _ => hK⟩
    exact ⟨∅,fun u v s t => (good ⟨u,v,s,t⟩).elim⟩
  let K := fun F => (sel F).choose
  refine ⟨fun F => pick e (K F ∩ A),fun F => pick e (K F \ B),?_⟩
  intro S sa se bad F fs sz ins
  have hK : Disjoint (K F) F ∧ Slim P x a e (K F) ∧ P.Moves x y v (K F)ᶜ :=
    (sel F).choose_spec (fun g => sa (fs g)) (fun g => se (fs g)) sz ins
  have n : ¬ Disjoint (K F) S := fun hj => bad ⟨⟨a,ev⟩,K F,hj,hK.2.1.1,hK.2.2⟩
  obtain ⟨c,ck,cs⟩ := not_disjoint_iff.mp n
  refine ⟨c,cs,disjoint_left.mp hK.1 ck,fun g =>
    picked e hK.2.1.1 (mem_inter.mpr ⟨ck,g⟩),fun g => picked e hK.2.1.2 (mem_sdiff.mpr ⟨ck,?_⟩)⟩
  simp only [B,A,mem_insert]
  rintro (rfl|rfl|g') <;> contradiction

variable [Fintype V]

theorem short_except2 (h : P.Blank x y) (he : P.miss y e)
    (_hk : 4 ≤ (P.missing x).card) (hv : v ∈ shortV P x y e) :
    (except2 P x y v e 1).card ≤ 2 := by
  obtain ⟨a,ev,m⟩ := short_rule h he hv
  obtain ⟨I,O,hit⟩ := hits_rule ev m
  let u := I ∅
  let w := I {u}
  refine le_trans (card_le_card ?_) (card_le_two (a := (u,w)) (b := (w,u)))
  rintro ⟨g,d⟩ hd
  obtain ⟨el,bad⟩ := (mem_filter.mp hd).2
  obtain ⟨sa,se⟩ := el.avoid ev
  let S : Finset (Fin D) := {g,d}
  have inside : S ⊆ P.missing x := by
    intro j hj
    by_contra ng
    have n : (S ∩ P.missing x).card ≤ 1 := by
      have neq : S ∩ P.missing x ≠ S := by
        intro eq
        exact ng (mem_inter.mp (show j ∈ S ∩ P.missing x by rw [eq]; exact hj)).2
      have := card_lt_card (show S ∩ P.missing x ⊂ S from
        ⟨inter_subset_left,fun sb => neq (Subset.antisymm inter_subset_left sb)⟩)
      exact Nat.le_of_lt_succ (this.trans_le card_le_two)
    obtain ⟨K,dj,k,mu⟩ := m S sa se card_le_two n
    exact bad ⟨⟨_,ev⟩,K,dj,k.1,mu⟩
  obtain ⟨p,hp,_,eq,_⟩ := hit S sa se bad ∅ (empty_subset _) (by simp) (by simp)
  have hu : u ∈ S := by rw [show u = p from (eq (inside hp)).symm]; exact hp
  obtain ⟨q,hq,ne,eq',_⟩ := hit S sa se bad {u}
    (singleton_subset_iff.mpr hu) (by simp) ((card_le_card inter_subset_left).trans (by simp))
  have qw : q = w := eq' (inside hq)
  have uw : u ≠ w := by
    intro e'
    exact ne (mem_singleton.mpr (qw.trans e'.symm))
  exact pair_small uw hu (qw ▸ hq)

end
end V6.DCount
