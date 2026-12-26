import V6.Failure
import V6.RowMove
namespace V6.Color
open Row Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P Q R : Color V D} {x y w z v u : V}
    {a b i j η ξ : Fin D} {K F I : Finset (Fin D)}

/-- An admissible move with at most four colors, at most one inside. -/
def Tiny (P : Color V D) (x y v : V) (F : Finset (Fin D)) : Prop :=
  ∃ K : Finset (Fin D), Disjoint K F ∧ K.card ≤ 4 ∧
    (K ∩ P.missing x).card ≤ 1 ∧ Moves P x y v Kᶜ

theorem off_transfer (hn : x ≠ y) (hb : ¬ P.adj x y)
    (ha : P.edge y z a) (hv : P.edge x v a) (ae : a ≠ η)
    (ho : Off P Q x K) (he : Q.edge y z a) (my : Q.miss y η) (mz : Q.miss z η)
    (ka : a ∈ K) (ke : η ∈ K) : Moves P x y v Kᶜ := by
  have exv := (ho.star v a).mpr hv
  have vx : x ≠ v := adj_ne ⟨_,hv⟩
  have vy : v ≠ y := by rintro rfl; exact hb ⟨_,hv⟩
  have hz : x ≠ z := by rintro rfl; exact hb ⟨_,P.symm ha⟩
  have eq : (Q.cut x v).edge y z a :=
    ⟨he,fun h => h.elim (fun a => hn a.1.symm) (fun a => hz a.1.symm)⟩
  obtain ⟨A,hs,hg⟩ := Row.restore eq ka ke (Q := (Q.cut x v).cut y z)
    ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩ (cut_preserve (cut_preserve my))
      (cut_preserve (cut_preserve mz))
  have hx : A.miss x a := hg (cut_preserve (cut_miss exv)) (.inl ae)
  have hy : A.miss y a := hg (cut_miss eq) (.inl ae)
  obtain ⟨B,hB,hK⟩ := Row.close hs hn (fun h => hb ((ho.adj x y).mp (cut_adj.mp h).1)) hx hy ka
  refine ⟨B,?_,?_,?_⟩
  · intro u w
    rw [aug,hB,aug,cut_adj,ho.adj,aug]
    by_cases h : u = x ∧ w = v ∨ w = x ∧ u = v
    · have g : P.adj u w := by
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨_,hv⟩
        · exact ⟨_,P.symm hv⟩
      exact iff_of_true (.inr h) (.inl g)
    · simp [h]
  · rw [hB,aug,cut_adj]
    rintro (⟨_,n⟩|⟨_,h⟩|⟨_,h⟩)
    · exact n (.inl ⟨rfl,rfl⟩)
    · exact vy h
    · exact hn h
  · intro u w i hi
    have n := mem_compl.mp hi
    rw [hK u w i n]
    refine ⟨fun e => ⟨(ho.keep u w i n).mpr e,?_⟩,fun e => (ho.keep u w i n).mp e.1⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact n (P.uniq hv e ▸ ka)
    · exact n (P.uniq hv (P.symm e) ▸ ka)

theorem free_move (h : P.Blank x y) (ha : P.edge y z a) (hv : P.edge x v a)
    (my : P.miss y η) (fa : a ∉ F) (fe : η ∉ F) (hf : P.Free x z a η F) :
    Tiny P x y v F := by
  have ae : a ≠ η := by rintro rfl; exact my ⟨_,ha⟩
  have na : a ∉ P.missing x := fun t => mem_missing.mp t ⟨_,hv⟩
  have ne : η ∉ P.missing x := fun t => h.block.disj h.ne h.empty (mem_missing.mp t) my
  rcases hf with mz | ⟨i,hi,ia,fi,b,nb,ba,fb,s⟩
  · have oo : Off P P x {a,η} :=
      ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    refine ⟨{a,η},by simp [fa,fe],card_le_two.trans (by decide),?_,
      off_transfer h.ne h.empty ha hv ae oo ha my mz (by simp) (by simp)⟩
    have ht : Disjoint ({a,η} : Finset _) (P.missing x) := by simp [na,ne]
    simp [disjoint_iff_inter_eq_empty.mp ht]
  let K : Finset (Fin D) := {a,η,b,i}
  have nb' : b ∉ P.missing x := fun t => nb (mem_missing.mp t)
  have ca : (K ∩ P.missing x).card ≤ 1 := by
    suffices K ∩ P.missing x ⊆ {i} from (card_le_card this).trans (by simp)
    intro j hj
    obtain ⟨e,f⟩ := mem_inter.mp hj
    simp only [K,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · contradiction
    · simp
  refine ⟨K,by simp [K,fa,fe,fb,fi],
    (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two))),ca,?_⟩
  have oo : Off P (P.sweep x i b) x K := Off.sweep P x (by simp [K]) (by simp [K])
  have ha' : (P.sweep x i b).edge y z a := (sweep_fixed ia.symm ba.symm).mpr ha
  have my' : (P.sweep x i b).miss y η := (sweep_at_y h.block h.ne h.empty hi).mpr my
  rcases s with s|⟨c,hc,ca,_,s⟩
  · exact off_transfer h.ne h.empty ha hv ae oo ha' my' s (by simp [K]) (by simp [K])
  have ck : c ∈ K := by rcases hc with rfl|rfl <;> simp [K]
  have gg := oo.join (Off.sweep _ _ (i := i) (by simp [K] : i ∈ K) ck)
  rw [union_idempotent] at gg
  have bb := h.transfer oo.adj
  exact off_transfer h.ne h.empty ha hv ae gg ((sweep_fixed ia.symm ca.symm).mpr ha')
    ((sweep_at_y bb.block bb.ne bb.empty (sweep_at_x.mpr hi)).mpr my') s
    (by simp [K]) (by simp [K])

end
end V6.Color
