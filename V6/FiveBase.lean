import V6.TwoEnds
import V6.FanStep
import V6.ForkRule
import V6.ArmsFour
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-! Section 3.3, two paths from a mark. -/
namespace V6.Five
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {K : Finset (Fin D)} {x y z w t v u : V} {e a b c f d : Fin D}

/-- The cardinality condition is the one obtained from a low-degree root. -/
structure Base (G : Graph V) (P : Color V D) (K : Finset (Fin D)) (x y z : V)
    (e : Fin D) : Prop where
  crit : G.Critical D
  frame : Frame G P x y
  ke : e ∈ K
  only : ∀ i ∈ K, i ≠ e → P.miss x i
  my : P.miss y e
  xz : x ≠ z
  yz : ∃ a ∈ K, P.edge y z a
  size : 2 * D + 7 ≤ 3 * K.card
  large : 34 ≤ D

structure Path (G : Graph V) (P : Color V D) (K : Finset (Fin D)) (x y z w t : V)
    (c : Fin D) : Prop where
  xw : x ≠ w
  yw : y ≠ w
  xt : x ≠ t
  yt : y ≠ t
  zt : z ≠ t
  zw : ∃ b ∈ K, P.edge z w b
  kc : c ∈ K
  ec : P.edge w t c
  low : 3 * G.deg t < D

theorem Base.deny (h : Base G P K x y z e) : ¬Row.Completes K P x y :=
  fun ⟨Q,a,_⟩ => h.frame.B.block Q a

def J (K : Finset (Fin D)) (P : Color V D) (t : V) := K ∩ P.missing t

omit [Fintype V] in
theorem mem_J : c ∈ J K P t ↔ c ∈ K ∧ P.miss t c := by
  rw [J, mem_inter, mem_missing]

theorem Path.observed (h : Base G P K x y z e) (p : Path G P K x y z w t c) :
    ((P.missing t)ᶜ).card = G.deg t := by
  rw [card_compl,Fintype.card_fin,missing_card_other p.xt.symm p.yt.symm,h.frame.deg]
  have := h.crit.cap t
  omega

theorem Path.many (h : Base G P K x y z e) (p : Path G P K x y z w t c) :
    K.card ≤ (J K P t).card + G.deg t := by
  have sub : K ⊆ J K P t ∪ (P.missing t)ᶜ := by
    intro i hi
    by_cases m : i ∈ P.missing t
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hi,m⟩))
    · exact mem_union.mpr (.inr (mem_compl.mpr m))
  rw [← p.observed h]
  exact (card_le_card sub).trans (card_union_le _ _)

theorem Path.four (h : Base G P K x y z e) (p : Path G P K x y z w t c) :
    4 ≤ (J K P t).card := by
  have := h.size
  have := h.large
  have := p.low
  have := p.many h
  omega

theorem Path.disjoint (h : Base G P K x y z e) (p : Path G P K x y z w t c)
    (q : Path G P K x y z v u f) : w ≠ u := by
  have b := h.crit.val_degree (G.symm (h.frame.edge p.ec))
  unfold Graph.p at b
  have := p.low
  have := q.low
  rintro rfl
  omega

theorem sep (h : Base G P K x y z e) (p : Path G P K x y z w t c)
    (q : Path G P K x y z v u f) (ne : (w,t) ≠ (v,u)) : w ≠ v := by
  rintro rfl
  have tu : t ≠ u := fun eq => ne (Prod.ext rfl eq)
  obtain ⟨a,ka,ea⟩ := h.yz
  obtain ⟨b,kb,eb⟩ := p.zw
  let L : Row.Sites V := ⟨x,y,z,w,t,u,h.frame.B.ne,h.xz,p.xw,p.xt,q.xt,
    adj_ne ⟨_,ea⟩,p.yw,p.yt,q.yt,adj_ne ⟨_,eb⟩,p.zt,q.zt,
    adj_ne ⟨_,p.ec⟩,adj_ne ⟨_,q.ec⟩,tu⟩
  obtain ⟨m,hm,n,hn,mn⟩ := one_lt_card.mp ((by decide : 1 < 4).trans_le (p.four h))
  have sz : 1 < (((J K P u).erase m).erase n).card := by
    have := pred_card_le_card_erase (s := J K P u) (a := m)
    have := pred_card_le_card_erase (s := (J K P u).erase m) (a := n)
    have := q.four h
    omega
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp sz
  obtain ⟨ni,hmi⟩ := mem_erase.mp hi
  obtain ⟨mi,hi'⟩ := mem_erase.mp hmi
  obtain ⟨nj,hmj⟩ := mem_erase.mp hj
  obtain ⟨mj,hj'⟩ := mem_erase.mp hmj
  exact h.deny (Row.twoEnds (L := L) h.frame.B.empty h.ke ka kb p.kc q.kc
    h.only h.my ea eb p.ec q.ec (mem_J.mp hm).1 (mem_J.mp hn).1
    (mem_J.mp hi').1 (mem_J.mp hj').1 (mem_J.mp hm).2 (mem_J.mp hn).2
    (mem_J.mp hi').2 (mem_J.mp hj').2 mn mi.symm mj.symm ni.symm nj.symm ij)

theorem lowFork (fork : Arms.ForkRule V D)
    (h : Base G P K x y z e) (p : Path G P K x y z w t c)
    (q : Path G P K x y z v u f) (wv : w ≠ v) :
    t ≠ u ∧ c ≠ f ∧ (P.sees t f ∨ P.sees u c) := by
  obtain ⟨a,ka,ea⟩ := h.yz
  obtain ⟨b,kb,eb⟩ := p.zw
  obtain ⟨d,kd,ed⟩ := q.zw
  have L : Arms.Sites x y z w v t u :=
    ⟨h.frame.B.ne,h.xz,p.xw,q.xw,p.xt,q.xt,adj_ne ⟨_,ea⟩,p.yw,q.yw,p.yt,q.yt,
      adj_ne ⟨_,eb⟩,adj_ne ⟨_,ed⟩,p.zt,q.zt,wv,adj_ne ⟨_,p.ec⟩,p.disjoint h q,
      q.disjoint h p,adj_ne ⟨_,q.ec⟩⟩
  let M := J K P t ∩ J K P u
  let A := (P.missing t)ᶜ
  let B := (P.missing u)ᶜ
  have sub : K ⊆ M ∪ (A ∪ B) := by
    intro i hi
    by_cases mt : i ∈ P.missing t
    · by_cases mu : i ∈ P.missing u
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨mem_inter.mpr ⟨hi,mt⟩,mem_inter.mpr ⟨hi,mu⟩⟩))
      · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_compl.mpr mu))))
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_compl.mpr mt))))
  have lb : 3 + (A ∩ B).card ≤ M.card := by
    have := (card_le_card sub).trans (card_union_le _ _)
    have ca : A.card = G.deg t := p.observed h
    have cb : B.card = G.deg u := q.observed h
    have := card_union_add_card_inter A B
    have := h.size
    have := p.low
    have := q.low
    omega
  refine fork L h.frame.B.empty h.deny h.ke ka kb kd p.kc q.kc h.only h.my
    ea eb ed p.ec q.ec M (by omega) ?_ ?_ ?_
  · exact fun _ hm => (mem_J.mp (mem_inter.mp hm).1).1
  · exact fun _ hm => ⟨(mem_J.mp (mem_inter.mp hm).1).2,(mem_J.mp (mem_inter.mp hm).2).2⟩
  · by_cases sz : 4 ≤ M.card
    · exact .inl sz
    right
    intro i _
    by_cases mt : P.miss t i
    · exact .inl mt
    right
    by_contra mu
    have pos : 0 < (A ∩ B).card := card_pos.mpr ⟨i,mem_inter.mpr
      ⟨mem_compl.mpr (fun g => mt (mem_missing.mp g)),
       mem_compl.mpr (fun g => mu (mem_missing.mp g))⟩⟩
    omega

end
end V6.Five

