import V6.JointOmitBase

/-! At each possible ordered edge the image color recovers the missing
label. For an exceptional label its component endpoints recover the
possible edges. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t v u : V} {d h e : Fin D} {E : Finset (V × V)}

def demand (P : Color V D) (h : Fin D) (r : V × V) :=
  if P.edge r.1 r.2 h then P.missing r.2 else ∅

def good (P : Color V D) (x y : V) (h : Fin D) (r : V × V) :=
  (demand P h r).filter fun d => ¬ obstruct P x y r.2 d h

def bad (P : Color V D) (x y : V) (h : Fin D) (r : V × V) :=
  (demand P h r).filter fun d => obstruct P x y r.2 d h

omit [Fintype V] in
theorem mem_demand {r : V × V} :
    d ∈ demand P h r ↔ P.edge r.1 r.2 h ∧ P.miss r.2 d := by
  unfold demand
  split <;> simp_all only [mem_missing,not_mem_empty,false_and,true_and]

omit [Fintype V] in
theorem mem_bad {r : V × V} :
    d ∈ bad P x y h r ↔
      (P.edge r.1 r.2 h ∧ P.miss r.2 d) ∧ obstruct P x y r.2 d h := by
  rw [bad,mem_filter,mem_demand]

omit [Fintype V] in
theorem split_demand (P : Color V D) (x y : V) (h : Fin D) (r : V × V) :
    (demand P h r).card = (good P x y h r).card + (bad P x y h r).card := by
  rw [add_comm]
  exact (filter_card_add_filter_neg_card_eq_card (fun d => obstruct P x y r.2 d h)).symm

theorem good_count (P : Color V D) (x y : V) (h : Fin D) (r : V × V) :
    (∑ Q : Space P x y, (good Q.val x y h r).card) ≤ Fintype.card (Space P x y) := by
  let f (p : Σ _ : Space P x y, Fin D) :=
    if hn : ¬ obstruct p.1.val x y r.2 p.2 h then interchange p.1 r.2 p.2 h hn else p.1
  rw [← card_sigma,← card_univ]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  rintro ⟨Q,d⟩ hq ⟨R,i⟩ hr eq
  obtain ⟨qd,oq⟩ := mem_filter.mp (mem_sigma.mp hq).2
  obtain ⟨ri,or'⟩ := mem_filter.mp (mem_sigma.mp hr).2
  have eQ : ¬ obstruct Q.val x y r.2 d h := oq
  have eR : ¬ obstruct R.val x y r.2 i h := or'
  change f ⟨Q,d⟩ = f ⟨R,i⟩ at eq
  simp only [f,dif_pos eQ,dif_pos eR] at eq
  obtain ⟨rfl,rfl⟩ := interchange_inj (mem_demand.mp qd).1 (mem_demand.mp ri).1 eQ eR eq
  rfl

omit [Fintype V] in
theorem bad_sum (P : Color V D) (x y : V) (h : Fin D) (E : Finset (V × V)) :
    (∑ r ∈ E, (bad P x y h r).card) =
      ∑ d, (E.filter fun r => d ∈ bad P x y h r).card := by
  have step (r) : (bad P x y h r).card = ∑ d, if d ∈ bad P x y h r then 1 else (0:ℕ) := by
    rw [sum_boole,filter_mem_eq_inter,univ_inter]
    simp
  simp_rw [step]
  rw [sum_comm]
  simp only [sum_boole,Nat.cast_id]

theorem bad_four (P : Color V D) (x y : V) (h d : Fin D) (E : Finset (V × V)) :
    (E.filter fun r => d ∈ bad P x y h r).card ≤ 4 := by
  by_cases eq : d = h
  · have ne (r : V × V) : d ∉ bad P x y h r := by
      intro hd
      obtain ⟨wt,md⟩ := (mem_bad.mp hd).1
      exact md ⟨_,eq.symm ▸ P.symm wt⟩
    simp [ne]
  refine le_trans ?_ (exceptional_card (P := P) univ x y eq)
  apply card_le_card_of_injOn Prod.snd
  · intro r hr
    obtain ⟨⟨_,mt⟩,hit⟩ := mem_bad.mp (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mt⟩,hit.imp And.left And.left⟩
  · rintro ⟨v,t⟩ ht ⟨w,u⟩ hu eq
    obtain ⟨⟨vt,_⟩,_⟩ := mem_bad.mp (mem_filter.mp ht).2
    obtain ⟨⟨wu,_⟩,_⟩ := mem_bad.mp (mem_filter.mp hu).2
    change t = u at eq
    cases eq
    cases P.det (P.symm vt) (P.symm wu)
    rfl

theorem bad_eta (b : P.Blank x y) (he : P.miss y h)
    (tx : ∀ r ∈ E, r.2 ≠ x) (d : Fin D) :
    (E.filter fun r => d ∈ bad P x y h r).card ≤ if d ∈ P.outside x h then 1 else 0 := by
  have ex (r) (hr : r ∈ E.filter fun r => d ∈ bad P x y h r) :
      P.edge r.1 r.2 h ∧ P.miss r.2 d ∧ d ∈ P.outside x h ∧
      r.2 ≠ y ∧ P.link d h y r.2 := by
    obtain ⟨re,rb⟩ := mem_filter.mp hr
    obtain ⟨⟨wt,md⟩,no⟩ := mem_bad.mp rb
    exact ⟨wt,md,eta_obstruction b he wt (tx r re) md no⟩
  split
  · apply card_le_one.mpr
    rintro ⟨v,t⟩ ht ⟨w,u⟩ hu
    obtain ⟨vt,mt,out,ty,yt⟩ := ex _ ht
    obtain ⟨wu,mu,_,uy,yu⟩ := ex _ hu
    have dh := (mem_filter.mp out).2.2
    have eq : u = t := (third dh ty.symm (.inr he) (.inl mt) (.inl mu) yt yu).resolve_left uy
    cases eq
    cases P.det (P.symm vt) (P.symm wu)
    rfl
  · rename_i n
    exact le_of_eq (card_eq_zero.mpr (eq_empty_of_forall_not_mem fun r hr =>
      n (ex r hr).2.2.1))

end
end V6.Joint
