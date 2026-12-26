import V6.ArmsOpen

/-!
Arrange the three internal edge colors in the common missing set, retaining
the last two edges. Each round can retain a previously obtained membership.
-/
namespace V6.Arms
open Color Finset
variable {V : Type} {D : ℕ} {K J : Finset (Fin D)}
  {a b d c f e p : Fin D} {B C : Prop}

theorem Palette.replaceB (k : Palette K a b d c f)
    (kp : p ∈ K) (pa : p ≠ a) (pd : p ≠ d) (pc : p ≠ c) (pf : p ≠ f) :
    Palette K a p d c f :=
  ⟨k.ka,kp,k.kd,k.kc,k.kf,pa.symm,k.ad,k.ac,k.af,pd,pc,pf,k.dc,k.df,k.cf⟩

theorem Palette.flipAB (k : Palette K a b d c f) : Palette K b a d c f :=
  ⟨k.kb,k.ka,k.kd,k.kc,k.kf,k.ab.symm,k.bd,k.bc,k.bf,k.ad,k.ac,k.af,k.dc,k.df,k.cf⟩

def Ready (V : Type) (K : Finset (Fin D)) (B C : Prop) :=
  ∃ a b d c f e J, Bad V K a b d c f e J ∧ Palette K a b d c f ∧
    a ∈ J ∧ e ∈ J ∧ e ≠ b ∧ e ≠ d ∧ (B → b ∈ J) ∧ (C → d ∈ J)

theorem Ready.rev (r : Ready V K B C) : Ready V K C B := by
  obtain ⟨a,b,d,c,f,e,J,h,k,ha,he,eb,ed,hb,hd⟩ := r
  exact ⟨a,d,b,f,c,e,J,h.rev,k.rev,ha,he,ed,eb,hd,hb⟩

variable [Fintype V]

theorem Bad.start (h : Bad V K a b d c f e J) (k : Palette K a b d c f) (he : e ∈ J)
    (hb : B → b ∈ J) (hd : C → d ∈ J) : Ready V K B C := by
  obtain ⟨p,hp,pb,pd,hh⟩ := h.ready k he
  by_cases ha : a ∈ J
  · exact ⟨a,b,d,c,f,p,J,hh,k,ha,hp,pb,pd,hb,hd⟩
  let J' := insert a (J.erase p)
  have hw := hh.openA k hp pb pd ha
  obtain ⟨q,hq,qa,qb,qd⟩ := hw.fresh
  exact ⟨a,b,d,c,f,q,J',hw.toFresh hq qa qb qd pb pd,k,mem_insert_self _ _,hq,qb,qd,
    fun t => mem_insert_of_mem (mem_erase.mpr ⟨pb.symm,hb t⟩),
    fun t => mem_insert_of_mem (mem_erase.mpr ⟨pd.symm,hd t⟩)⟩

theorem Bad.startB (h : Bad V K a b d c f b J) (k : Palette K a b d c f)
    (hb : B → b ∈ J) (hd : C → d ∈ J) : Ready V K B C := by
  obtain ⟨p,hp,pa,pb,pd⟩ := h.fresh
  have kp := h.key.2.2.2.2.2.2.2.2 hp
  have pc : p ≠ c := fun he => h.key.2.2.1 (he ▸ hp)
  have pf : p ≠ f := fun he => h.key.2.2.2.1 (he ▸ hp)
  have hh := h.move kp pb.symm (.inr hp)
  rw [Equiv.swap_apply_of_ne_of_ne k.ab pa.symm, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne k.bd.symm pd.symm] at hh
  rcases hh with ⟨hh,_⟩|hh
  · exact hh.start k hp hb hd
  exact hh.start (k.replaceB kp pa pd pc pf) hp (fun _ => hp) hd

theorem Bad.prepare (h : Bad V K a b d c f e J) (k : Palette K a b d c f)
    (hb : B → b ∈ J) (hd : C → d ∈ J) : Ready V K B C := by
  by_cases he : e = b
  · subst e
    exact h.startB k hb hd
  by_cases hg : e = d
  · subst e
    exact (h.rev.startB k.rev hd hb).rev
  obtain ⟨p,hp,pa,pb,pd⟩ := h.fresh
  exact (h.toFresh hp pa pb pd he hg).start k hp hb hd

theorem Ready.advance (r : Ready V K B C) : Ready V K True C := by
  obtain ⟨a,b,d,c,f,e,J,h,k,ha,he,eb,ed,_,hd⟩ := r
  by_cases hb : b ∈ J
  · exact ⟨a,b,d,c,f,e,J,h,k,ha,he,eb,ed,fun _ => hb,hd⟩
  have ke := h.key.2.2.2.2.1
  have ec : e ≠ c := fun g => h.key.2.2.1 (g ▸ he)
  have ef : e ≠ f := fun g => h.key.2.2.2.1 (g ▸ he)
  have hh := h.move k.kb eb (.inl he)
  rw [Equiv.swap_apply_of_ne_of_ne h.key.1 k.ab, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne ed.symm k.bd.symm] at hh
  rcases hh with ⟨hh,_⟩|hh
  · have hw := hh.move k.ka k.ab.symm (.inr ha)
    rw [Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne k.bd.symm k.ad.symm] at hw
    exact (hw.resolve_left (fun t => t.2 rfl)).prepare k.flipAB (fun _ => ha) hd
  exact hh.prepare (k.replaceB ke h.key.1.symm ed ec ef) (fun _ => he) hd

end V6.Arms
