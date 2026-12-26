import V6.FailCoverPack

/-! The conflict relation is directed from an end to a middle vertex.
Distinct middle vertices bound every outgoing degree by one. The
incoming average is therefore at most one on each remaining subfamily. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

variable {E : Finset (V × V)}

def incoming (E : Finset (V × V)) (p : V × V) := E.filter (fun v => v.2 = p.1)
def outgoing (E : Finset (V × V)) (p : V × V) := E.filter (fun v => p.2 = v.1)

omit [Fintype V] in
theorem outdegree (inj : Set.InjOn Prod.fst (E : Set (V × V))) (p : V × V) :
    (outgoing E p).card ≤ 1 :=
  card_le_one.mpr fun _ a _ b => inj (mem_filter.mp a).1 (mem_filter.mp b).1
    ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

omit [Fintype V] in
theorem indegree (inj : Set.InjOn Prod.fst (E : Set (V × V))) (pos : E.Nonempty) :
    ∃ p ∈ E, (incoming E p).card ≤ 1 := by
  have eq : (∑ p ∈ E, (incoming E p).card) = ∑ p ∈ E, (outgoing E p).card := by
    simp only [incoming,outgoing,card_filter]
    exact sum_comm
  by_contra! no
  have lt := sum_lt_sum_of_nonempty pos (fun p hp => no p hp)
  rw [eq] at lt
  exact not_le.mpr lt (sum_le_sum fun p _ => outdegree inj p)

omit [Fintype V] in
theorem choose_nonconflicting (inj : Set.InjOn Prod.fst (E : Set (V × V)))
    (self : ∀ p ∈ E, p.2 ≠ p.1) (n : ℕ) (many : 3*n ≤ E.card) :
    ∃ A ⊆ E, A.card = n ∧ ∀ p ∈ A, ∀ v ∈ A, p.2 ≠ v.1 := by
  induction n generalizing E with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,inc⟩ := indegree inj (card_pos.mp (by omega))
    let B := insert p (incoming E p ∪ outgoing E p)
    have bc : B.card ≤ 3 := by
      have a := card_insert_le p (incoming E p ∪ outgoing E p)
      have b := card_union_le (incoming E p) (outgoing E p)
      have := outdegree inj p
      unfold B
      omega
    have count : 3*n ≤ (E \ B).card := by
      have eq := card_sdiff_add_card_inter E B
      have lt : (E ∩ B).card ≤ B.card := card_le_card inter_subset_right
      omega
    obtain ⟨A,sub,sz,free⟩ := ih (inj.mono (show ↑(E \ B) ⊆ (E : Set (V × V))
      from fun _ h => (mem_sdiff.mp h).1)) (fun v hv => self _ (mem_sdiff.mp hv).1) count
    have out (v) (mv : v ∈ A) := (mem_sdiff.mp (sub mv)).2
    have inside (v) (mv : v ∈ A) := (mem_sdiff.mp (sub mv)).1
    have pa : p ∉ A := fun m => out _ m (mem_insert_self _ _)
    refine ⟨insert p A,insert_subset hp (sub.trans sdiff_subset),by rw [card_insert_of_not_mem pa,sz],?_⟩
    intro v mv w mw
    rcases mem_insert.mp mv with vp|mv
    · subst v
      rcases mem_insert.mp mw with wp|mw
      · subst w
        exact self p hp
      · exact fun bad => out w mw (mem_insert_of_mem (mem_union_right _
          (mem_filter.mpr ⟨inside _ mw,bad⟩)))
    rcases mem_insert.mp mw with wp|mw
    · subst w
      exact fun bad => out v mv (mem_insert_of_mem (mem_union_left _
        (mem_filter.mpr ⟨inside _ mv,bad⟩)))
    exact free v mv w mw

omit [Fintype V] in
theorem pick_four (inj : Set.InjOn Prod.fst (E : Set (V × V)))
    (self : ∀ p ∈ E, p.2 ≠ p.1) (many : 12 ≤ E.card) :
    ∃ a : Fin 4 → V × V, Function.Injective a ∧ (∀ i, a i ∈ E) ∧
      ∀ i j, (a i).2 ≠ (a j).1 := by
  obtain ⟨A,sub,sz,free⟩ := choose_nonconflicting inj self 4 many
  let φ := (Fintype.equivFinOfCardEq (show Fintype.card A = 4 by rwa [Fintype.card_coe])).symm
  refine ⟨fun i => (φ i).val,?_,fun i => sub (φ i).property,
    fun i j => free _ (φ i).property _ (φ j).property⟩
  exact fun _ _ eq => φ.injective (Subtype.ext eq)

end
end V6.FailCover
