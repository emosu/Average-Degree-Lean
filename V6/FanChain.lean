import V6.FanSpare

/-! A strong local property for degrees at most ten. -/
namespace V6.Graph
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y w v t k z : V} {e b i c a : Fin D} {S : Finset (Fin D)}

def goodAt (G : Graph V) (D : ℕ) (x : V) : Finset V :=
  (G.N x).filter (fun y => G.deg y = D ∧ ∀ z ∈ G.N y, z ≠ x → 10 < G.deg z)

namespace Chain

/-- S records the initial x-edge colors of earlier vertices, excluding
the present vertex. Transitions are tested in the initial coloring. -/
inductive Walk (G : Graph V) (P : Color V D) (x y : V) : V → Fin D → Finset (Fin D) → Prop
  | start {w c} : P.edge x w c → P.miss y c → Walk G P x y w c ∅
  | next {v e S c t w} : Walk G P x y v e S → Test G P x v c t → P.edge x w c → c ∉ S → e ≠ c →
      Walk G P x y w c (insert e S)

theorem Walk.here (r : Walk G P x y v e S) : P.edge x v e ∧ e ∉ S := by
  cases r with
  | start he _ => exact ⟨he,not_mem_empty _⟩
  | next _ _ he hne h => exact ⟨he,fun g => (mem_insert.mp g).elim h.symm hne⟩

theorem Walk.realize (R : Walk G P x y v e S) (h : Small G D x) (f : Frame G P x y)
    (ak : P.edge x k a) (ha : a ∉ S) (g : Test G P x k b z) :
    ∃ Q, Frame G Q x v ∧ Q.miss v e ∧
      (∀ j, P.sees x j → j ∉ S → j ≠ e → Fixed P Q j) ∧ Test G Q x k b z ∧
      ((P.miss x b ∨ b ∈ S) → Q.miss x b) := by
  have kx : k ≠ x := (adj_ne (P := P) (u := x) (v := k) ⟨_,ak⟩).symm
  induction R with
  | @start w c ew my =>
    have ky : k ≠ y := fun l => f.B.empty ⟨_,l ▸ ak⟩
    have zy : z ≠ y := fun l => not_le.mpr (h.high f.blank) (l ▸ g.low)
    obtain ⟨i,mx,_,_,ib⟩ := spare h f h.low h.low b
    have ic : i ≠ c := fun l => mx ⟨_,l.symm ▸ ew⟩
    have m : Test G P x y c x := ⟨h.low,.inl ⟨my,rfl⟩⟩
    obtain ⟨Q,F,M,Z,T⟩ := slide f ew m (fun e' => (my ⟨_,e'⟩).elim) ic g kx ky ib zy
    refine ⟨Q,F,M,fun j hj _ jc => Z j jc (fun l => mx (l ▸ hj)),T,?_⟩
    intro l
    have ms := l.resolve_right (not_mem_empty _)
    exact (Z b (fun l' => ms ⟨_,l'.symm ▸ ew⟩) ib.symm).miss.mpr ms
  | @next v e S c t w r m ew hn ec ih =>
    have ae : a ≠ e := fun l => ha (mem_insert.mpr (.inl l))
    have kv : k ≠ v := fun l => ae (P.uniq (l ▸ ak) r.here.1)
    obtain ⟨Q,F,M,Z,T,U⟩ := ih (fun l => ha (mem_insert.mpr (.inr l)))
    have fc := Z c ⟨_,ew⟩ hn ec.symm
    obtain ⟨R,F',M',Z',T',U'⟩ := advance h F ((fc _ _).mpr ew) (m.same fc) M ec T kx kv
    refine ⟨R,F',M',?_,T',?_⟩
    · intro j hj hn' jc
      have jn : j ∉ S := fun l => hn' (mem_insert.mpr (.inr l))
      have je : j ≠ e := fun l => hn' (mem_insert.mpr (.inl l))
      have f' := Z j hj jn je
      exact f'.trans (Z' j (by
        obtain ⟨v',e'⟩ := hj
        exact ⟨_,(f' _ _).mpr e'⟩) jc je)
    · intro l
      have bc : b ≠ c := by
        rintro rfl
        rcases l with l | l
        · exact l ⟨_,ew⟩
        · exact (mem_insert.mp l).elim ec.symm hn
      apply U' bc
      rcases l with l | l
      · exact .inl (U (.inl l))
      · exact (mem_insert.mp l).imp_right (fun l' => U (.inr l')) |>.symm

theorem Small.alternative (h : Small G D x) (f : Frame G P x y) :
    ∃ v ∈ G.goodAt D x, v ≠ y := by
  obtain ⟨j, mj⟩ := exists_miss_end f.B.empty ((f.deg y).le.trans (h.crit.cap y))
  have s : P.sees x j := by
    by_contra n
    exact f.B.block.disj f.B.ne f.B.empty n mj
  obtain ⟨v0, hv0⟩ := s
  let W := univ.filter (fun S : Finset (Fin D) => ∃ v e, Walk G P x y v e S)
  have ne : W.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,v0,j,.start hv0 mj⟩⟩
  obtain ⟨S, hs, best⟩ := exists_max_image W Finset.card ne
  obtain ⟨v,e,r⟩ := (mem_filter.mp hs).2
  have ev := r.here.1
  have vy : v ≠ y := fun l => f.B.empty ⟨_,l ▸ ev⟩
  have vx : v ≠ x := (adj_ne (P := P) (u := x) (v := v) ⟨_,ev⟩).symm
  have nt {b z} (g : Test G P x v b z) : False := by
    have eb : e ≠ b := fun l => g.no (l ▸ ev)
    obtain ⟨Q,F,_,_,T,U⟩ := r.realize h f ev r.here.2 g
    have n : ¬ (P.miss x b ∨ b ∈ S) := fun l => T.excludes h F (U l)
    have sb : P.sees x b := by
      by_contra a
      exact n (.inl a)
    obtain ⟨w, ew⟩ := sb
    have ext : Walk G P x y w b (insert e S) := .next r g ew (fun a => n (.inr a)) eb
    have p := best (insert e S) (mem_filter.mpr ⟨mem_univ _,w,b,ext⟩)
    rw [card_insert_of_not_mem r.here.2] at p
    exact Nat.not_succ_le_self _ p
  refine ⟨v,mem_filter.mpr ⟨mem_N.mpr (f.edge ev),?_,?_⟩,vy⟩
  · by_contra hn
    have t : 0 < (P.missing v).card := by
      rw [missing_card_other vx vy, f.deg]
      exact Nat.sub_pos_of_lt (lt_of_le_of_ne (h.crit.cap v) hn)
    obtain ⟨b,mb⟩ := card_pos.mp t
    exact nt (b := b) (z := x) ⟨h.low,.inl ⟨mem_missing.mp mb,rfl⟩⟩
  · intro z hz zx
    by_contra! le
    have e' := (f.E v z).mpr (mem_N.mp hz)
    obtain ⟨b,hb⟩ := e'.resolve_right (fun t => t.elim (fun g => vx g.1) (fun g => zx g.1))
    exact nt (b := b) (z := z) ⟨le,.inr ⟨hb,zx⟩⟩

end Chain

/-- A vertex of degree at most ten has at least two full neighbors
that have no other neighbor of degree at most ten. -/
theorem Critical.two_good (h : G.Critical D) (hD : 31 ≤ D) (hx : G.deg x ≤ 10) :
    2 ≤ (G.goodAt D x).card := by
  have s : Chain.Small G D x := ⟨h,hD,hx⟩
  have g {y} (e : G.adj x y) : ∃ v ∈ G.goodAt D x, v ≠ y := by
    obtain ⟨P,B,E,_⟩ := h.blank e
    exact s.alternative (P := P) ⟨B,E⟩
  obtain ⟨y,e⟩ := h.neighbor x
  obtain ⟨v,hv,_⟩ := g e
  obtain ⟨w,hw,ne⟩ := g (mem_N.mp (mem_filter.mp hv).1)
  exact one_lt_card.mpr ⟨w,hw,v,hv,ne⟩

end
end V6.Graph


