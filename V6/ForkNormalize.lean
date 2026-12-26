import V6.ForkOptimal
import V6.ArmsGame
import V6.ArmsSetup

namespace V6.Fork
open Color Arms Finset
variable {V : Type} [Fintype V] {D : ℕ} {K J : Finset (Fin D)} {a b d c f e : Fin D}

theorem Bad.inJ (h : Bad V K a b d c f e J)
    (ha : a ∈ J) (hb : b ∈ J) (hd : d ∈ J) (he : e ∈ J) :
    Bad V K a b d c f c J ∨ Bad V K a b d c f f J := by
  by_cases g : e = b
  · subst e
    exact .inl (h.onArm hb)
  by_cases j : e = d
  · subst e
    exact .inr (h.rev.onArm hd).rev
  have nc := h.key.2.2.1
  have ne {p} (hp : p ∈ J) : p ≠ c := fun eq => nc (eq ▸ hp)
  have hh := h.move h.key.2.2.2.2.2.2.2.1 (ne he) (.inl he)
  rw [Equiv.swap_apply_of_ne_of_ne h.key.1 (ne ha),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm g) (ne hb),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm j) (ne hd)] at hh
  exact .inl (hh.elim And.left id)

theorem Bad.position (h : Bad V K a b d c f e J) (s : Best V K J a b d)
    (ha : a ∈ J) (hb : b ∈ J) (hd : d ∈ J) :
    Bad V K a b d c f c J ∨ Bad V K a b d c f f J := by
  by_cases he : e ∈ J
  · exact h.inJ ha hb hd he
  by_cases hg : 4 ≤ J.card
  · have hn : ¬ J ⊆ {a,b,d} := by
      intro sub
      have h₁ := hg.trans ((card_le_card sub).trans
        ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)))
      omega
    obtain ⟨p,hp,hn⟩ := not_subset.mp hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact (h.fromOut s he hp hn.1 hn.2.1 hn.2.2).inJ ha hb hd hp
  have ne {u v} (hu : u ∈ J) (hv : v ∉ J) : u ≠ v := fun g => hv (g ▸ hu)
  have nc := h.key.2.2.1
  have nf := h.key.2.2.2.1
  obtain ⟨P,x,y,z,w,v,t,u,H⟩ := h
  have small := H.small.resolve_left hg
  have mt : P.miss t f := (small f H.kf).resolve_right (fun g => g ⟨_, P.symm H.ef⟩)
  have mu : P.miss u c := (small c H.kc).resolve_left (fun g => g ⟨_, P.symm H.ec⟩)
  rcases small e H.ke with ht|hu
  · have ce : e ≠ c := by rintro rfl; exact ht ⟨_, P.symm H.ec⟩
    have hh := H.step H.kc ce (.inl ht) (.inr mu)
    rw [Equiv.swap_apply_of_ne_of_ne (ne ha he) (ne ha nc),
      Equiv.swap_apply_of_ne_of_ne (ne hb he) (ne hb nc),
      Equiv.swap_apply_of_ne_of_ne (ne hd he) (ne hd nc)] at hh
    exact .inl (hh.elim And.left id)
  · have fe : e ≠ f := by rintro rfl; exact hu ⟨_, P.symm H.ef⟩
    have hh := H.step H.kf fe (.inr mt) (.inl hu)
    rw [Equiv.swap_apply_of_ne_of_ne (ne ha he) (ne ha nf),
      Equiv.swap_apply_of_ne_of_ne (ne hb he) (ne hb nf),
      Equiv.swap_apply_of_ne_of_ne (ne hd he) (ne hd nf)] at hh
    exact .inr (hh.elim And.left id)

theorem Bad.distinctLast (h : Bad V K a b d c f c J)
    (ha : a ∈ J) (hb : b ∈ J) (hd : d ∈ J) (cf : c ≠ f) : False := by
  have ne {u v} (hu : u ∈ J) (hv : v ∉ J) : u ≠ v := fun g => hv (g ▸ hu)
  have nc := h.key.2.2.1
  have nf := h.key.2.2.2.1
  obtain ⟨ab,ad,bd⟩ := h.distinct
  obtain ⟨P,x,y,z,w,v,t,u,H⟩ := h
  have k : Palette K a b d c f := ⟨H.ka,H.kb,H.kd,H.kc,H.kf,ab,ad,ne ha nc,
    ne ha nf,bd,ne hb nc,ne hb nf,ne hd nc,ne hd nf,cf⟩
  obtain ⟨Q,hQ,xa,xb,xd,xf,ya,yc,za,zb,zd,wb,wc,vd,vf⟩ :=
    setup H.sites k H.blank H.blocked H.only H.my H.ea H.eb H.ed H.ec H.ef
      (H.absent a ha).1 (H.absent b hb).1 (H.absent d hd).1
      (H.absent a ha).2 (H.absent b hb).2 (H.absent d hd).2 (H.cross.resolve_left cf)
  exact game9 H.sites k hQ xa xb xd xf ya yc za zb zd wb wc vd vf

end V6.Fork
