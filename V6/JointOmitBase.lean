import V6.ConcentrationFlip
import V6.SpecialGraph
import V6.ForcedMean

/-! Omitted edge colors in Section 7. Recolor the component meeting
the terminal unless it ends at an endpoint of the blank. Internal
visits to the endpoints do not change either of the prescribed sets. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t v u : V} {d h e : Fin D} {E : Finset (V × V)}

def endsAt (P : Color V D) (t u : V) (d h : Fin D) : Prop :=
  P.link d h t u ∧ (P.miss u d ∨ P.miss u h)

def obstruct (P : Color V D) (x y t : V) (d h : Fin D) : Prop :=
  endsAt P t x d h ∨ endsAt P t y d h

omit [Fintype V] in
theorem change_safe (ok : ¬ endsAt P t u d h) (c : Fin D) :
    (P.change d h t).miss u c ↔ P.miss u c := by
  rw [change_miss]
  split
  · rename_i link
    have safe := not_or.mp (show ¬ (P.miss u d ∨ P.miss u h) from fun a => ok ⟨link,a⟩)
    by_cases cd : c = d
    · simp [cd,safe.1,safe.2]
    by_cases ch : c = h
    · simp [ch,safe.1,safe.2]
    rw [Equiv.swap_apply_of_ne_of_ne cd ch]
  · rfl

def interchange (Q : Space P x y) (t : V) (d h : Fin D)
    (ok : ¬ obstruct Q.val x y t d h) : Space P x y :=
  ⟨Q.val.change d h t,fun u v => change_adj.trans (Q.property.1 u v),
    fun c => (change_safe (not_or.mp ok).1 c).trans (Q.property.2.1 c),
    fun c => (change_safe (not_or.mp ok).2 c).trans (Q.property.2.2 c)⟩

omit [Fintype V] in
theorem interchange_edge {Q : Space P x y} (wt : Q.val.edge v t h)
    (ok : ¬ obstruct Q.val x y t d h) :
    (interchange Q t d h ok).val.edge v t d := by
  apply (interchange Q t d h ok).val.symm
  change (Q.val.change d h t).edge t v d
  rw [change_edge,if_pos (show Q.val.link d h t t from .refl),Equiv.swap_apply_left]
  exact Q.val.symm wt

omit [Fintype V] in
theorem interchange_inj {Q R : Space P x y} {i : Fin D}
    (qt : Q.val.edge v t h) (rt : R.val.edge v t h)
    (oq : ¬ obstruct Q.val x y t d h) (or' : ¬ obstruct R.val x y t i h)
    (eq : interchange Q t d h oq = interchange R t i h or') : Q = R ∧ d = i := by
  have ed := interchange_edge qt oq
  rw [eq] at ed
  have di := (interchange R t i h or').val.uniq ed (interchange_edge rt or')
  cases di
  have ec : Q.val.change d h t = R.val.change d h t := congrArg Subtype.val eq
  have eq' := congrArg (fun S : Color V D => S.change d h t) ec
  simp only [change_twice] at eq'
  exact ⟨Subtype.ext eq',rfl⟩

theorem eta_inside (b : P.Blank x y) (he : P.miss y h) (md : P.miss x d)
    (wt : P.edge v t h) (tx : t ≠ x) (mt : P.miss t d) :
    ¬ P.touches x y d h t := by
  have ty : t ≠ y := by rintro rfl; exact he ⟨_,P.symm wt⟩
  have dh : d ≠ h := by rintro rfl; exact mt ⟨_,P.symm wt⟩
  have xy := b.block.linked b.ne b.empty md he
  intro hit
  have xt : P.link d h x t :=
    hit.elim link_symm fun p => xy.trans (link_symm p)
  exact (third dh b.ne (.inl md) (.inr he) (.inl mt) xy xt).elim tx ty

theorem eta_obstruction (b : P.Blank x y) (he : P.miss y h)
    (wt : P.edge v t h) (tx : t ≠ x) (mt : P.miss t d)
    (bad : obstruct P x y t d h) :
    d ∈ P.outside x h ∧ t ≠ y ∧ P.link d h y t := by
  have ty : t ≠ y := by rintro rfl; exact he ⟨_,P.symm wt⟩
  have dh : d ≠ h := by rintro rfl; exact mt ⟨_,P.symm wt⟩
  have dx : ¬ P.miss x d :=
    fun mx => eta_inside b he mx wt tx mt (bad.imp And.left And.left)
  have hx : ¬ P.miss x h := fun mx => b.block.disj b.ne b.empty mx he
  exact ⟨mem_filter.mpr ⟨mem_univ _,dx,dh⟩,ty,
    link_symm (bad.resolve_left (fun a => a.2.elim dx hx)).1⟩

end
end V6.Joint
