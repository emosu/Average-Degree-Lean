import V6.ForkAction
import Mathlib.Data.Finset.Max
namespace V6.Fork
open Color Arms Finset
variable {V : Type} {D : ℕ} {K J : Finset (Fin D)} {a b d c f e p : Fin D}

/-- Maximize the number of internal edges whose colors are jointly missing. -/
def score (J : Finset (Fin D)) (a b d : Fin D) : ℕ :=
  (if a ∈ J then 1 else 0) + (if b ∈ J then 1 else 0) + (if d ∈ J then 1 else 0)

def Best (V : Type) (K J : Finset (Fin D)) (a b d : Fin D) :=
  ∀ {A B M C F E}, Bad V K A B M C F E J → score J A B M ≤ score J a b d

theorem Best.rev (s : Best V K J a b d) : Best V K J a d b := by
  intro A B M C F E h
  have h' := s h
  unfold score at *
  omega

theorem Bad.maximize (h : Bad V K a b d c f e J) :
    ∃ A B M C F E, Bad V K A B M C F E J ∧ Best V K J A B M := by
  classical
  let U := (range 4).filter fun n =>
    ∃ A B M C F E, Bad V K A B M C F E J ∧ score J A B M = n
  have hu {A B M C F E} (g : Bad V K A B M C F E J) : score J A B M ∈ U := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_, A,B,M,C,F,E,g,rfl⟩
    unfold score
    split_ifs <;> omega
  have hn : U.Nonempty := ⟨_,hu h⟩
  obtain ⟨A,B,M,C,F,E,g,eq⟩ := (mem_filter.mp (max'_mem U hn)).2
  refine ⟨A,B,M,C,F,E,g,?_⟩
  intro A' B' M' C' F' E' g'
  rw [eq]
  exact le_max' U _ (hu g')

theorem Bad.fresh (h : Bad V K a b d c f e J)
    (hn : ¬ (a ∈ J ∧ b ∈ J ∧ d ∈ J)) : ∃ p ∈ J, p ≠ a ∧ p ≠ b ∧ p ≠ d := by
  obtain ⟨P,x,y,z,w,v,t,u,H⟩ := h
  by_contra! he
  have sub : J ⊆ {a,b,d} := by
    intro p hp
    simp
    by_cases g : p = a
    · exact .inl g
    by_cases f : p = b
    · exact .inr (.inl f)
    exact .inr (.inr (he p hp g f))
  have eq := eq_of_subset_of_card_le sub
    (((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)).trans H.size)
  rw [eq] at hn
  simp at hn

variable [Fintype V]

theorem Bad.fromOut (h : Bad V K a b d c f e J) (s : Best V K J a b d)
    (out : e ∉ J) (hp : p ∈ J) (pa : p ≠ a) (pb : p ≠ b) (pd : p ≠ d) :
    Bad V K a b d c f p J := by
  have hn : e ≠ p := fun g => out (g.symm ▸ hp)
  have hh := h.move (h.key.2.2.2.2.2.2.2.2 hp) hn (.inr hp)
  rw [Equiv.swap_apply_of_ne_of_ne h.key.1 pa.symm] at hh
  rcases hh with ⟨g,_⟩|g
  · exact g
  by_cases hb : b = e
  · have nd : d ≠ e := hb ▸ h.distinct.2.2.symm
    rw [hb,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne nd pd.symm] at g
    have hl := s g
    simp [score,hb,hp,out] at hl
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hb pb.symm] at g
  by_cases hd : d = e
  · rw [hd,Equiv.swap_apply_left] at g
    have hl := s g
    simp [score,hd,hp,out] at hl
    omega
  rwa [Equiv.swap_apply_of_ne_of_ne hd pd.symm] at g

theorem Bad.onArm (h : Bad V K a b d c f b J) (hb : b ∈ J) :
    Bad V K a b d c f c J := by
  have g := h.move h.key.2.2.2.2.2.2.2.1 h.key.2.1 (.inl hb)
  rw [Equiv.swap_apply_left] at g
  rcases g with ⟨g,ne⟩|g
  · rwa [Equiv.swap_apply_of_ne_of_ne h.key.1 ne.symm] at g
  exact (g.key.2.1 rfl).elim

theorem Bad.atFresh (h : Bad V K a b d c f e J) (s : Best V K J a b d)
    (hp : p ∈ J) (pa : p ≠ a) (pb : p ≠ b) (pd : p ≠ d) :
    Bad V K a b d c f p J := by
  by_cases he : e ∈ J
  · by_cases eb : e = b
    · subst e
      exact (h.onArm he).fromOut s h.key.2.2.1 hp pa pb pd
    by_cases ed : e = d
    · subst e
      exact ((h.rev.onArm he).rev).fromOut s h.key.2.2.2.1 hp pa pb pd
    by_cases ne : e = p
    · exact ne ▸ h
    have g := h.move (h.key.2.2.2.2.2.2.2.2 hp) ne (.inr hp)
    rw [Equiv.swap_apply_of_ne_of_ne h.key.1 pa.symm,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm eb) pb.symm,Equiv.swap_apply_of_ne_of_ne (Ne.symm ed) pd.symm] at g
    exact g.elim And.left id
  exact h.fromOut s he hp pa pb pd

theorem Bad.first (h : Bad V K a b d c f e J) (s : Best V K J a b d) : a ∈ J := by
  by_contra ha
  obtain ⟨p,hp,pa,pb,pd⟩ := h.fresh (fun g => ha g.1)
  have hh := h.atFresh s hp pa pb pd
  have g := hh.move h.key.2.2.2.2.2.1 pa (.inl hp)
  rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne pb.symm h.distinct.1.symm,
    Equiv.swap_apply_of_ne_of_ne pd.symm h.distinct.2.1.symm] at g
  have hl := s (g.elim And.left id)
  simp [score,hp,ha] at hl
  omega

theorem Bad.arm (h : Bad V K a b d c f e J) (s : Best V K J a b d) : b ∈ J := by
  by_contra hb
  have ha := h.first s
  obtain ⟨p,hp,pa,pb,pd⟩ := h.fresh (fun g => hb g.2.1)
  have hh := h.atFresh s hp pa pb pd
  obtain ⟨ab,ad,bd⟩ := h.distinct
  have g := hh.move h.key.2.2.2.2.2.2.1 pb (.inl hp)
  rw [Equiv.swap_apply_of_ne_of_ne pa.symm ab,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne pd.symm bd.symm] at g
  rcases g with ⟨g,_⟩|g
  · have l := g.move h.key.2.2.2.2.2.1 ab.symm (.inr ha)
    rw [Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne bd.symm ad.symm] at l
    have sb : Best V K J b a d := by
      intro A B M C F E h'
      have hl := s h'
      unfold score at *
      omega
    exact hb ((l.resolve_left (fun t => t.2 rfl)).first sb)
  have hl := s g
  simp [score,hp,hb] at hl
  omega

end V6.Fork
