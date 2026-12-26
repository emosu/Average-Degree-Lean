import V6.JointIncidence
import V6.JointFirst
import V6.JointFourChange
import V6.JointProp
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}
variable {δ : Fin D} {C H : Finset (Fin D)} {l n r b N : ℕ}

def Many (R T : Finset (Fin D)) (fixed : Bool) (r : ℕ) :=
  if fixed then 2 ≤ T.card else R.card ≤ r*T.card

/-- Representation of a color after j enlargements. -/
structure Supply (P : Color V D) (x y : V) (c : Fin D) (R : Finset (Fin D))
    (fixed : Bool) (j n r : ℕ) : Prop where
  out : c ∉ P.missing x
  seen : P.sees y c
  offers : ∀ t, P.miss t c → Many R (targets P x t c R fixed j n) fixed r

structure Room (P : Color V D) (x : V) (I R : Finset (Fin D))
    (fixed : Bool) (l b r n : ℕ) : Prop where
  sub : R ⊆ P.missing x
  fixed_size : fixed = true → R = P.missing x \ I ∧ R.card = 3
  large : fixed = false → R = P.missing x ∧ r*(2*b+5) ≤ R.card
  pos : 3 ≤ r
  budget : b+2 ≤ n
  palettes : (if fixed then I.card else 8+l) + (11+2*l) ≤ b

omit [Fintype V] in
theorem Room.cap (a : Room P x I R fixed l b r n) (m : Allowed P x y v fixed I l H) :
    H.card ≤ b := by
  have cnt := card_sdiff_add_card_inter H (P.missing x)
  have inc : (H ∩ P.missing x).card ≤ if fixed then I.card else 8+l := by
    cases fixed
    · exact m.ins rfl
    · apply card_le_card
      intro i hi
      obtain ⟨h,mx⟩ := mem_inter.mp hi
      exact of_not_not fun no => disjoint_left.mp m.reserve h (mem_sdiff.mpr ⟨mx,no⟩)
  have := a.palettes
  have := m.out
  omega

omit [Fintype V] in
theorem Room.plenty (a : Room P x I R fixed l b r n)
    (h : Many R H fixed r) (hf : fixed = false) : 2*b+5 ≤ H.card := by
  rw [Many,if_neg (by simp [hf])] at h
  have rp := a.pos
  exact Nat.le_of_mul_le_mul_left ((a.large hf).2.trans h) (by omega)

omit [Fintype V] in
theorem Room.choose (a : Room P x I R fixed l b r n)
    (m : Allowed P x y v fixed I l H)
    (many : Many R (targets P x t δ R fixed j n) fixed r) (c : Fin D) :
    ∃ i ∈ targets P x t δ R fixed j n, i ∉ H ∧ i ≠ c := by
  let T := targets P x t δ R fixed j n
  by_contra! no
  have sub : T ⊆ insert c (R ∩ H) := by
    intro i hi
    by_cases ih : i ∈ H
    · exact mem_insert_of_mem (mem_inter.mpr ⟨(mem_filter.mp hi).1,ih⟩)
    exact mem_insert.mpr (.inl (no i hi ih))
  have cnt := (card_le_card sub).trans (card_insert_le _ _)
  cases fixed
  · have one := a.plenty many rfl
    have two := (card_le_card (show R ∩ H ⊆ H from inter_subset_right)).trans (a.cap m)
    unfold T at cnt
    omega
  · have dj : Disjoint R H := (a.fixed_size rfl).1.symm ▸ m.reserve.symm
    rw [disjoint_iff_inter_eq_empty.mp dj,card_empty] at cnt
    exact (by omega : ¬ 2 ≤ T.card) many

omit [Fintype V] in
theorem no_supply (blank : P.Blank x y) (adj : P.adj x v)
    (a : Room P x I R fixed l b r n) (m : Allowed P x y v fixed I l H)
    (free : c ∉ H) (s : Supply P x y c R fixed j n r) (miss : P.miss v c) : False := by
  obtain ⟨i,hi,ih,_⟩ := a.choose m (s.offers v miss) c
  obtain ⟨ir,_,o⟩ := mem_filter.mp hi
  obtain ⟨Q,U,dj,_,_,off,mi⟩ := o H ((a.cap m).trans (by have := a.budget; omega))
  have dis := disjoint_insert_right.mpr ⟨ih,disjoint_insert_right.mpr ⟨free,dj⟩⟩
  have move := move_transfer m.move off dis
  obtain ⟨B,eq,no,ag⟩ := move
  have mx : Q.miss x i := by
    intro s
    obtain ⟨z,ez⟩ := s
    exact mem_missing.mp (a.sub ir) ⟨z,(off.star z i).mp ez⟩
  have aug : ∀ u w, B.aug x v u w ↔ P.aug x y u w :=
    fun u w => (eq u w).trans (by simp only [Color.aug,off.adj])
  have blocked : B.blocked x v := fun T et => blank.block T (fun u w => (et u w).trans (aug u w))
  exact blocked.disj (adj_ne adj) no ((ag.miss (mem_compl.mpr ih)).mp mx)
    ((ag.miss (mem_compl.mpr ih)).mp mi)

theorem no_inside_edge (blank : P.Blank x y) (adj : P.adj x v)
    (a : Room P x I R fixed l b r n) (m : Allowed P x y v fixed I l H)
    (tx : t ≠ x) (vt : P.edge v t c) (free : c ∉ H) (dm : P.miss t δ)
    (dh : δ ∉ H) (many : Many R (targets P x t δ R fixed j n) fixed r) :
    c ∉ P.missing x := by
  intro ci
  obtain ⟨i,hi,ih,ic⟩ := a.choose m many c
  obtain ⟨ir,_,o⟩ := mem_filter.mp hi
  obtain ⟨Q,U,dj,_,_,off,mi⟩ := o (insert c H)
    ((card_insert_le _ _).trans (by have := a.budget; have := a.cap m; omega))
  rw [disjoint_insert_left] at dj
  have dc : δ ≠ c := fun h => dm ⟨v,h.symm ▸ P.symm vt⟩
  have dis := disjoint_insert_right.mpr ⟨ih,disjoint_insert_right.mpr ⟨dh,dj.2⟩⟩
  exact inside_stop blank adj tx vt m free ci (a.sub ir) off (mem_insert_self _ _)
    (by simp [Ne.symm ic,Ne.symm dc,dj.1]) dis mi

end
end V6.Joint
