import V6.RowStep
import V6.FanDegree

namespace V6.Color
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : ℕ} {P Q R : Color V D} {x y w t v u r s : V}
    {i j k c a b : Fin D} {S : Finset (Fin D)}

/-- Equality of specified color classes. -/
def Agree (S : Finset (Fin D)) (P Q : Color V D) : Prop :=
  ∀ r s a, a ∈ S → (P.edge r s a ↔ Q.edge r s a)

theorem Agree.refl : Agree S P P := fun _ _ _ _ => Iff.rfl
theorem Agree.symm (h : Agree S P Q) : Agree S Q P := fun r s a ha => (h r s a ha).symm
theorem Agree.trans (h : Agree S P Q) (g : Agree S Q R) : Agree S P R :=
  fun r s a ha => (h r s a ha).trans (g r s a ha)
theorem Agree.miss (h : Agree S P Q) (hi : i ∈ S) : P.miss w i ↔ Q.miss w i :=
  not_congr (exists_congr fun t => h w t i hi)
theorem Agree.link (h : Agree S P Q) (hi : i ∈ S) (hj : j ∈ S) :
    P.link i j x y → Q.link i j x y :=
  Relation.ReflTransGen.mono (fun u v h' => h'.imp (h u v i hi).mp (h u v j hj).mp)
theorem Agree.cut (h : Agree S P Q) : Agree S (P.cut w t) (Q.cut w t) :=
  fun r s a ha => and_congr (h r s a ha) Iff.rfl

def Part (S : Finset (Fin D)) (P : Color V D) (u v : V) : Prop := ∃ c ∈ S, P.edge u v c
def SamePart (S : Finset (Fin D)) (P Q : Color V D) : Prop :=
  ∀ u v, Part S P u v ↔ Part S Q u v

theorem Agree.support (h : Agree S P Q) : SamePart S P Q := by
  intro u v
  constructor
  · rintro ⟨c,hc,e⟩; exact ⟨c,hc,(h u v c hc).mp e⟩
  · rintro ⟨c,hc,e⟩; exact ⟨c,hc,(h u v c hc).mpr e⟩

theorem SamePart.trans (h : SamePart S P Q) (g : SamePart S Q R) : SamePart S P R :=
  fun u v => (h u v).trans (g u v)
theorem same_change (hi : i ∈ S) (hj : j ∈ S) : SamePart S (P.change i j x) P := by
  intro u v
  constructor
  · rintro ⟨a,ha,e⟩
    rw [change_edge] at e
    by_cases h : P.link i j x u
    · rw [if_pos h] at e
      exact ⟨_,Row.step_mem hi hj ha,e⟩
    · rw [if_neg h] at e
      exact ⟨_,ha,e⟩
  · rintro ⟨a,ha,e⟩
    by_cases h : P.link i j x u
    · exact ⟨_,Row.step_mem hi hj ha,by rwa [change_edge,if_pos h, Equiv.swap_apply_self]⟩
    · exact ⟨_,ha,by rwa [change_edge, if_neg h]⟩

/-- Recombine two disjoint palettes when their edge supports agree. -/
theorem splice (h : SamePart S P Q) :
    ∃ R : Color V D, (∀ u v, R.adj u v ↔ Q.adj u v) ∧ Agree S R P := by
  have noclash {u v i j} (hi : i ∈ S) (hj : j ∉ S)
      (a : P.edge u v i) (b : Q.edge u v j) : False := by
    obtain ⟨k,hk,f⟩ := (h u v).mp ⟨i,hi,a⟩
    exact hj (Q.uniq f b ▸ hk)
  let R : Color V D := {
    edge := fun u v c => if c ∈ S then P.edge u v c else Q.edge u v c
    symm := by
      intro u v c g; split at g <;> rename_i h'
      · rw [if_pos h']; exact P.symm g
      · rw [if_neg h']; exact Q.symm g
    loop := by
      intro u c g; split at g
      · exact P.loop g
      · exact Q.loop g
    det := by
      intro u v w c g f; split at g <;> rename_i h'
      · rw [if_pos h'] at f; exact P.det g f
      · rw [if_neg h'] at f; exact Q.det g f
    uniq := by
      intro u v c d g f
      split at g <;> split at f
      · exact P.uniq g f
      · exact (noclash (by assumption) (by assumption) g f).elim
      · exact (noclash (by assumption) (by assumption) f g).elim
      · exact Q.uniq g f }
  refine ⟨R,?_,fun u v a ha => by simp [R, ha]⟩
  intro u v
  simp only [adj, R]
  constructor
  · rintro ⟨c,g⟩
    split at g
    · obtain ⟨k,hk,f⟩ := (h u v).mp ⟨c,by assumption,g⟩
      exact ⟨k,f⟩
    · exact ⟨c,g⟩
  · rintro ⟨c,g⟩
    by_cases a : c ∈ S
    · obtain ⟨k,hk,f⟩ := (h u v).mpr ⟨c,a,g⟩
      exact ⟨k,by rwa [if_pos hk]⟩
    · exact ⟨c,by rwa [if_neg a]⟩

theorem cut_miss_right (e : P.edge w t i) : (P.cut w t).miss t i := by
  rintro ⟨s,g,n⟩
  exact n (.inr ⟨P.det g (P.symm e),rfl⟩)

theorem restore (he : P.adj w t) (ha : ∀ u v, Q.adj u v ↔ (P.cut w t).adj u v)
    (hw : Q.miss w i) (ht : Q.miss t i) :
    ∃ R : Color V D, (∀ u v, R.adj u v ↔ P.adj u v) ∧ ∀ u v j, j ≠ i → (R.edge u v j ↔ Q.edge u v j) := by
  have hn : ¬ Q.adj w t := fun e => (cut_adj.mp ((ha _ _).mp e)).2 (.inl ⟨rfl,rfl⟩)
  refine ⟨fill (adj_ne he) hn hw ht,?_,?_⟩
  case refine_2 =>
    intro u v j hj
    exact ⟨fun h => h.elim id (fun b => (hj b.2).elim), Or.inl⟩
  intro u v
  rw [fill_adj,aug,ha,cut_adj]
  constructor
  · rintro (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.1
    · exact he
    · exact adj_symm he
  · intro e
    by_cases h : u = w ∧ v = t ∨ v = w ∧ u = t
    · exact .inr h
    · exact .inl ⟨e,h⟩

end
end V6.Color
