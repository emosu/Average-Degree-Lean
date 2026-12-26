import V6.JointFourPick

/-! The second use of the two-move lemma. A pair of distinct labels
must meet the opposite palette, since otherwise two disjoint changes
would preserve the common edge color and both moves. -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D : ℕ} {P : Color V D} {x y z w v t u : V}
    {i l k c δ ε : Fin D} {K H R S U : Finset (Fin D)} {E : Finset (V × V)}
variable {Q : Color V D} {fixed : Bool} {j n b : ℕ}

private theorem moved_small [Fintype V] (mv : P.Moves x y v Kᶜ) (off : Row.Off P Q x S)
    (dj : Disjoint K S) (hi : i ∉ K) (hl : l ∉ K) (hk : k ∉ K) (hc : c ∉ K) :
    Q.Moves x y v {i,l,k,c} := by
  apply (move_transfer mv off dj).smaller
  intro a ha
  apply mem_compl.mpr
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl <;> assumption

variable [Fintype V]

theorem cover (h : P.Blank x y) (hd : ∀ z, P.deg x y z ≤ D) (cc : ¬ P.miss x c)
    (ew : P.edge w t c) (ev : P.edge v u c) (distinct : ¬ (w=v ∧ t=u ∨ w=u ∧ t=v))
    (tx : t ≠ x) (ux : u ≠ x) (mδ : P.miss t δ) (mε : P.miss u ε)
    (mw : P.Moves x y w Kᶜ) (mv : P.Moves x y v Hᶜ)
    (ck : c ∉ K) (ch : c ∉ H) (dk : δ ∉ K) (eh : ε ∉ H)
    (sub : R ⊆ P.missing x) (sk : K.card ≤ b) (sh : H.card ≤ b)
    (plenty : Plenty P x t u δ ε R K H fixed j n b)
    (budget : 2*b+j+10 ≤ n) (diff : δ ≠ ε) : ε ∈ K ∨ δ ∈ H := by
  by_contra no
  obtain ⟨ek,dh⟩ := not_or.mp no
  obtain ⟨i,l,k,hi,hl,hk,il,ik,lk,dj,fi,fl,fk⟩ := pick sub sk sh plenty diff
  obtain ⟨ir,_,oi⟩ := mem_filter.mp hi
  obtain ⟨lr,_,ol⟩ := mem_filter.mp hl
  have xi := mem_missing.mp (sub ir)
  have xl := mem_missing.mp (sub lr)
  have xk := mem_missing.mp (sub hk)
  let U := insert c (K ∪ H)
  have ub : U.card+j+4 ≤ n := by
    have := (card_insert_le c (K ∪ H)).trans (Nat.add_le_add_right (card_union_le K H) 1)
    unfold U
    omega
  obtain ⟨Q₁,Q₂,Q,J₁,J₂,r⟩ := offer_two oi ol dj U ub
  let S := insert i (insert δ J₁) ∪ insert l (insert ε J₂)
  have off : Row.Off P Q x S := r.first.join r.firstThen
  have nd : δ ∉ U := by
    have d : δ ≠ c := by rintro rfl; exact mδ ⟨_,P.symm ew⟩
    simp [U,d,dk,dh]
  have ne : ε ∉ U := by
    have d : ε ≠ c := by rintro rfl; exact mε ⟨_,P.symm ev⟩
    simp [U,d,ek,eh]
  have ni : i ∉ U := fun h => (mem_insert.mp h).elim (fun e => cc (e ▸ xi)) fi
  have nl : l ∉ U := fun h => (mem_insert.mp h).elim (fun e => cc (e ▸ xl)) fl
  have dis : Disjoint U S := by
    obtain ⟨d₁,d₂⟩ := disjoint_union_right.mp r.avoid
    simp only [S,disjoint_union_right,disjoint_insert_right]
    exact ⟨⟨ni,nd,d₁⟩,nl,ne,d₂⟩
  have dc : c ∉ S := disjoint_left.mp dis (mem_insert_self _ _)
  have ks : Disjoint K S := dis.mono_left fun _ hk => mem_insert_of_mem (mem_union_left _ hk)
  have hs : Disjoint H S := dis.mono_left fun _ hh => mem_insert_of_mem (mem_union_right _ hh)
  have star (i) : Q.miss x i ↔ P.miss x i :=
    not_congr (exists_congr fun z => off.star z i)
  have cap (z) : Q.deg x y z ≤ D := by
    have eq : Q.aug x y z = P.aug x y z := by
      funext q
      exact propext (by simp only [aug,off.adj])
    rw [Color.deg,eq]
    exact hd z
  have bad := two_moves (h.transfer off.adj) cap ((off.keep _ _ c dc).mpr ew)
    ((off.keep _ _ c dc).mpr ev) distinct tx.symm ux.symm r.both.1 r.both.2
    ((star _).mpr xi) ((star _).mpr xl) ((star _).mpr xk) (mt (star _).mp cc) il ik lk
  have ai := not_or.mp (mt mem_union.mpr fi)
  have al := not_or.mp (mt mem_union.mpr fl)
  have ak := not_or.mp (mt mem_union.mpr fk)
  exact bad.elim (fun n => n (moved_small mw off ks ai.1 al.1 ak.1 ck))
    (fun n => n (moved_small mv off hs ai.2 al.2 ak.2 ch))

end
end V6.Joint
