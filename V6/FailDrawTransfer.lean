import V6.FailDrawCost
import V6.FailDrawSum
import V6.FailVariationBound

/-! Losses in each intermediate coloring: at most two terminals
per ordered request, and at most one inverse per recovered vertex. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}

variable [Fintype V] {θ H : Color V D → ℝ}

theorem lost_two (ix : i ∈ P.missing x) (jx : j ∈ P.missing x) (go : g ∉ P.missing x) :
    ((Late.lost P x g i j).card:ℝ) ≤ 2 := by
  have sub : Late.lost P x g i j ⊆ Direct.lastTwo P x g i j := by
    intro t ht
    obtain ⟨tx,mi,h|⟨m,no⟩⟩ := (mem_filter.mp ht).2
    · have ln : P.link i g x t := of_not_not fun n => h ((off_path n).1.mpr mi)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,tx,ln,mi⟩)
    have je : j ∈ (P.sweep x i g).missing x := mem_missing.mpr (sweep_at_x.mpr (mem_missing.mp jx))
    have ge : g ∉ (P.sweep x i g).missing x := fun u =>
      go (mem_missing.mpr (sweep_at_x.mp (mem_missing.mp u)))
    by_contra hn
    exact no (Direct.off_hit tx je ge m (fun hit => hn (mem_union_right _ hit)))
  have k := Direct.combined ix go j
  exact_mod_cast (card_le_card sub).trans ((Nat.le_add_left _ _).trans k)

omit [Fintype V] in
theorem sweep_inside (P : Color V D) (x : V) (i j : Fin D) :
    (P.sweep x i j).missing x = P.missing x := by
  ext c
  simp only [mem_missing,sweep_at_x]

omit [Fintype V] in
theorem convert_inside (P : Color V D) (x : V) (d i : Fin D) :
    (Row.convert P x d i).missing x = P.missing x := by
  unfold Row.convert
  split <;> simp [sweep_inside]

omit [Fintype V] in
theorem post_inside (P : Color V D) (x : V) (g d i j : Fin D) :
    (Dispatch.post P x g d i j).missing x = P.missing x := by
  unfold Dispatch.post
  split <;> simp only [finish,sweep_inside,convert_inside]

theorem shift {r M L J v u : ℝ} (vr : 0 ≤ v)
    (ln : 0 ≤ L) (le : L ≤ 2) (jn : 0 ≤ J) (je : J ≤ M) (cnt : r ≤ J*L) :
    (1+v)*r ≤ (1+u)*J*L + 2*M*|v-u| := by
  have cap : J*L ≤ 2*M := (mul_le_mul je le ln (jn.trans je)).trans_eq (mul_comm _ _)
  have b := (mul_le_mul_of_nonneg_right (le_abs_self (v-u)) (mul_nonneg jn ln)).trans
    (mul_le_mul_of_nonneg_left cap (abs_nonneg _))
  linarith only [b,mul_le_mul_of_nonneg_left cnt (by positivity : 0 ≤ 1+v)]

def quota (P : Color V D) (x y : V) (e : Fin D) (l : ℕ)
    (R : Fin D → V → Finset (V × V)) (H : Color V D → ℝ) :=
  ∀ C d t, ((univ.filter fun z => ∃ w, (z,w) ∈ R d t ∧ Persistent P C x y z e l).card:ℝ) ≤ H C

theorem quota_failures (P : Color V D) (x y : V) (e : Fin D) (l : ℕ)
    (R : Fin D → V → Finset (V × V)) :
    quota P x y e l R (fun C => Persist.countZ C x y e (P.missing x) l) := by
  intro C d t
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro z hz
  obtain ⟨_,_,ps⟩ := (mem_filter.mp hz).2
  exact ps.1

theorem quota_marks (blank : P.Blank x y) (e : Fin D) (l : ℕ)
    (hm : ∀ d t, ∀ p ∈ R d t, p.1 ∈ P.marks x y) :
    quota P x y e l R (fun _ => ((P.missing x).card:ℝ)) := by
  intro C d t
  rw [← marks_card blank]
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro z hz
  obtain ⟨w,hw,_⟩ := (mem_filter.mp hz).2
  exact hm d t (z,w) hw

theorem stage_count (cap : quota P x y e l R H) (d g i j : Fin D) :
    let C := Row.convert P x d i
    (∑ t, ∑ p ∈ R d t, if TableLoss P x y p.1 p.2 t e g d i j l then (1:ℝ) else 0) ≤
      H C * (Late.lost C x g i j).card := by
  intro C
  have one (t) : (∑ p ∈ R d t, if TableLoss P x y p.1 p.2 t e g d i j l then (1:ℝ) else 0) ≤
      if t ∈ Late.lost C x g i j then H C else 0 := by
    split
    · rw [sum_boole]
      refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst ?_ ?_)) (cap C d t)
      · intro p hp
        obtain ⟨m,_,_,pers,_⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_univ _,p.2,m,pers⟩
      · intro p hp q hq eq
        exact Prod.ext eq (C.det (C.symm (mem_filter.mp hp).2.2.1) (C.symm (mem_filter.mp hq).2.2.1))
    · next no =>
        refine le_of_eq (sum_eq_zero fun p _ => if_neg ?_)
        exact fun hit => no hit.2.2.2
  refine (sum_le_sum (s:=univ) fun t _ => one t).trans_eq ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]

theorem row_count (P : Color V D) (x : V) (R : Fin D → V → Finset (V × V))
    (d g β i j : Fin D) :
    let C := Dispatch.post P x g d i j
    (∑ t, ∑ p ∈ R d t, if t ≠ x ∧ RowLoss P x p.1 p.2 t β g d i j then (1:ℝ) else 0) ≤
      ((Late.lost C x β j i).card:ℝ) := by
  intro C
  have one (t) : (∑ p ∈ R d t, if t ≠ x ∧ RowLoss P x p.1 p.2 t β g d i j then (1:ℝ) else 0) ≤
      if t ∈ Late.lost C x β j i then 1 else 0 := by
    split
    · rw [sum_boole]
      apply Nat.cast_le_one.mpr
      apply card_le_one.mpr
      rintro ⟨z,w⟩ hp ⟨z',w'⟩ hq
      obtain ⟨_,_,_,zw,wt,_⟩ := mem_filter.mp hp
      obtain ⟨_,_,_,zw',wt',_⟩ := mem_filter.mp hq
      have eq : w = w' := C.det (C.symm wt) (C.symm wt')
      subst w'
      exact Prod.ext (C.det (C.symm zw) (C.symm zw')) rfl
    · next no =>
        refine le_of_eq (sum_eq_zero fun p _ => if_neg ?_)
        rintro ⟨tx,_,_,_,mt,loss⟩
        exact no (mem_filter.mpr ⟨mem_univ _,tx,mt,loss⟩)
  refine (sum_le_sum (s:=univ) fun t _ => one t).trans_eq ?_
  rw [sum_boole,filter_mem_eq_inter,univ_inter]

end
end V6.FailDraw
