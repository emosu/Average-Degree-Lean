import V6.DMixChoice
import V6.DMixFee

/-! Inject each orientation of a mixed test into the terminal records.
For an outside edge the injection may change the coloring by a sweep. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
    {x y v t : V} {i m c : Fin D} {j : ℕ} {H K : Finset (Fin D)}

def lost (P : Color V D) (x : V) (c i : Fin D) :=
  univ.filter fun t => t ≠ x ∧ P.link i c x t ∧ P.miss t i

theorem lost_one (it : i ∈ P.missing x) (cx : c ∉ P.missing x) :
    (lost P x c i).card ≤ residual P x c i := by
  have mi := mem_missing.mp it
  have sc : ¬ P.miss x c := fun g => cx (mem_missing.mpr g)
  have ep (t) (ht : t ∈ lost P x c i) : P.endpoint x i c = some t := by
    obtain ⟨tx,l,m⟩ := (mem_filter.mp ht).2
    exact endpoint_of mi sc ⟨tx,l,.inl m⟩
  by_cases hz : (lost P x c i).Nonempty
  · obtain ⟨t,ht⟩ := hz
    obtain ⟨tx,l,m⟩ := (mem_filter.mp ht).2
    have nc : ¬ P.miss t c := exclusive tx l m
    have r : P.record x i c = none := by simp [record,ep t ht,nc]
    rw [residual,if_pos r]
    exact card_le_one.mpr fun a ha b hb => Option.some.inj ((ep a ha).symm.trans (ep b hb))
  rw [not_nonempty_iff_eq_empty.mp hz,card_empty]
  exact Nat.zero_le _

private theorem inj_trial {g d : Fin D} (T : Finset V)
    (h : ∀ v t, t ≠ x → P.edge v t g → P.miss t d → Can P x y v j {g,d} → t ∈ T) :
    (mixed P x y j g d).card ≤ T.card := by
  have ex (v) (hv : v ∈ mixed P x y j g d) : ∃ t ∈ T, P.edge v t g := by
    obtain ⟨⟨t,tx,e,m⟩,f⟩ := (mem_filter.mp hv).2
    exact ⟨t,h _ _ tx e m f,e⟩
  apply card_le_card_of_injOn (fun v => if hv : v ∈ mixed P x y j g d then (ex v hv).choose else v)
  · intro v hv
    rw [dif_pos hv]; exact (ex v hv).choose_spec.1
  · intro v hv u hu he
    change v ∈ mixed P x y j g d at hv
    change u ∈ mixed P x y j g d at hu
    simp only [dif_pos hv,dif_pos hu] at he
    have a := (ex v hv).choose_spec.2
    rw [he] at a
    exact P.det (P.symm a) (P.symm (ex u hu).choose_spec.2)

theorem primary_bound (h : P.Blank x y) (it : i ∈ P.missing x)
    (cx : c ∉ P.missing x) (j : ℕ) :
    (mixed P x y j i c).card ≤ (primary P x c j i).card := by
  apply inj_trial
  intro v t tx ei mt can
  obtain ⟨u,v⟩ := final_choice h (Row.Off.identity P x ∅) can tx ei it mt cx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,u⟩,v⟩

theorem secondary_hit (h : P.Blank x y) (it : i ∈ P.missing x)
    (cx : c ∉ P.missing x) (tx : t ≠ x) (ec : P.edge v t c) (mt : P.miss t i)
    (can : Can P x y v j {c,i}) (off : ¬ P.link i c x t) :
    t ∈ secondary (P.sweep x i c) x c j i := by
  have edge : (P.sweep x i c).edge v t i := by
    apply Color.symm
    rw [sweep_edge,if_pos off,Equiv.swap_apply_left]
    exact P.symm ec
  have ch : Row.Off P (P.sweep x i c) x {i,c} := Row.Off.sweep P x (by simp) (by simp)
  have f : Can P x y v j (insert i (insert c {i,c})) := by
    rw [show insert i (insert c ({i,c} : Finset (Fin D))) = ({c,i} : Finset (Fin D)) by
      ext a; simp only [mem_insert,mem_singleton]; tauto]
    exact can
  have lb := (final_choice h ch f tx edge it ((off_path off).1.mpr mt) cx).1
  rw [← off_missing ch] at lb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lb⟩,
    fun g => off (sweep_link.mp (record_spec g).2.1)⟩

theorem secondary_bound (h : P.Blank x y) (it : i ∈ P.missing x)
    (cx : c ∉ P.missing x) (j : ℕ) :
    (mixed P x y j c i).card ≤ residual P x c i + (secondary (P.sweep x i c) x c j i).card := by
  refine le_trans (b := (lost P x c i ∪ secondary (P.sweep x i c) x c j i).card) ?_
    ((card_union_le _ _).trans (Nat.add_le_add_right (lost_one it cx) _))
  apply inj_trial
  intro v t tx ec mt can
  by_cases l : P.link i c x t
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,tx,l,mt⟩)
  exact mem_union_right _ (secondary_hit h it cx tx ec mt can l)

end
end V6.DCount
