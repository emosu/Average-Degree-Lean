import V6.FailSelectBase

/-! Actual tests and flexible labels of a row. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}


def omissions (P : Color V D) (x : V) (a e β : Fin D) (fixed : Bool)
    (W I O : Finset (Fin D)) := insert β (excluded P x a e fixed W ∪ (I ∪ O))

def can (P : Color V D) (x w t : V) (a e : Fin D) (fixed : Bool)
    (R W I O : Finset (Fin D)) (g d : Fin D) :=
  Admits P x w t (shield (deny P x R W) I O a e) (insert e (insert a I)) (R \ I) g d fixed

def flex (P : Color V D) (x w t : V) (a e β : Fin D) (fixed : Bool)
    (R W I O : Finset (Fin D)) (g : Fin D) :=
  (P.missing t \ omissions P x a e β fixed W I O).filter (can P x w t a e fixed R W I O g)

def charges (P : Color V D) (x w t : V) (a e β : Fin D) (fixed : Bool)
    (R W I O : Finset (Fin D)) (g : Fin D) :=
  (P.missing t \ omissions P x a e β fixed W I O).filter
    fun d => ¬ can P x w t a e fixed R W I O g d

theorem flex_info (m : d ∈ flex P x w t a e β fixed R W I O g) :
    P.miss t d ∧ d ∉ omissions P x a e β fixed W I O ∧
      can P x w t a e fixed R W I O g d :=
  ⟨mem_missing.mp (mem_sdiff.mp (mem_filter.mp m).1).1,
    (mem_sdiff.mp (mem_filter.mp m).1).2,(mem_filter.mp m).2⟩

theorem flex_ne (ed : P.edge w t g) (m : d ∈ flex P x w t a e β fixed R W I O g) :
    d ≠ g := fun eq => (flex_info m).1 ⟨_,eq.symm ▸ P.symm ed⟩

theorem charges_cover (P : Color V D) (x w t : V) (a e β : Fin D) (fixed : Bool)
    (R W I O : Finset (Fin D)) (g : Fin D) :
    (P.missing t).card ≤ (charges P x w t a e β fixed R W I O g).card +
      (flex P x w t a e β fixed R W I O g).card +
      (P.missing t ∩ omissions P x a e β fixed W I O).card := by
  unfold charges flex
  rw [add_comm _ (card (filter _ _)),filter_card_add_filter_neg_card_eq_card,card_sdiff_add_card_inter]

theorem omit_count (op : opening P B x y z w a e R W I O) (β : Fin D) (fixed : Bool) :
    (omissions P x a e β fixed W I O).card ≤ (excluded P x a e fixed W).card+6 := by
  have s : (I ∪ O).card ≤ 5 := (card_union_le _ _).trans (Nat.add_le_add op.stage.ic op.stage.oc)
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
    (Nat.add_le_add_left s _)))

variable {T S : Finset (Fin D)}
structure Pair (T : Finset (Fin D)) (p : Bool → Fin D) : Prop where
  mem : ∀ i, p i ∈ T
  ne : ∀ i, p i ≠ p (!i)

theorem pair_of_two (size : 2 ≤ T.card) : ∃ p, Pair T p := by
  obtain ⟨c,d,hc,hd,cd⟩ := one_lt_card_iff.mp size
  exact ⟨fun b => if b then c else d,
    fun i => by cases i <;> simp [hc,hd],
    fun i => by cases i <;> simp [cd,Ne.symm cd]⟩

theorem pair_avoiding (many : 5 ≤ T.card) (small : S.card ≤ 3) :
    ∃ p, Pair T p ∧ ∀ i, p i ∉ S := by
  obtain ⟨p,ok⟩ := pair_of_two ((show 2 ≤ T.card - S.card by omega).trans (le_card_sdiff _ _))
  exact ⟨p,⟨fun i => (mem_sdiff.mp (ok.mem i)).1,ok.ne⟩,fun i => (mem_sdiff.mp (ok.mem i)).2⟩

variable [Fintype V] {p q : Bool → Fin D}

theorem Base.impossible (s : Base P x y z w a e β fixed R W l)
    (op : opening P B x y z w a e R W I O)
    (t₀ : Terminal P x y z w t (excluded P x a e fixed W) g)
    (u₀ : Terminal P x y z w u (excluded P x a e fixed W) h)
    (ng : g ∉ I ∪ O) (nh : h ∉ I ∪ O) (gh : g ≠ h)
    (pt : Pair (flex P x w t a e β fixed R W I O g) p)
    (qu : Pair (flex P x w u a e β fixed R W I O h) q)
    (ph : ∀ i, p i ≠ h) (qg : ∀ i, q i ≠ g) (cross : ∀ i j, p i ≠ q j) : False := by
  have tu : t ≠ u := fun eq => gh (P.uniq (eq ▸ t₀.edge) u₀.edge)
  let L : Sites V := ⟨x,y,z,w,t,u,s.blank.ne,s.xz,s.xw,t₀.xt,u₀.xt,
    adj_ne ⟨_,s.yz⟩,s.yw,t₀.yt,u₀.yt,adj_ne ⟨_,s.zw⟩,t₀.zt,u₀.zt,
    adj_ne ⟨_,t₀.edge⟩,adj_ne ⟨_,u₀.edge⟩,tu⟩
  obtain ⟨b,bk,be⟩ := op.last
  have o : Opened P B L (deny P x R W) I O a e b :=
    ⟨s.blank,s.forbid.1,s.forbid.2,s.my,op.stage,op.ma,op.me,be,
      mem_insert.mpr ((mem_insert.mp bk).imp_right fun i => mem_insert_of_mem i)⟩
  have labs : FourLabels g h p q := ⟨pt.ne,qu.ne,cross,
    fun i => ⟨flex_ne t₀.edge (pt.mem i),ph i⟩,fun i => ⟨qg i,flex_ne u₀.edge (qu.mem i)⟩⟩
  exact claim_8_1 s.witness rfl s.size o ⟨t₀.edge,u₀.edge,ng,nh⟩ labs
    (fun i => (flex_info (pt.mem i)).2.2) (fun i => (flex_info (qu.mem i)).2.2)

end
end V6.FailSelect
