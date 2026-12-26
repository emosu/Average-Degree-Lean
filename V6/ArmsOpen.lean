import V6.ArmsMove
namespace V6.Arms
open Color Row Finset
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {K J : Finset (Fin D)}
  {x y z w v t u : V} {a b d c f e p : Fin D}

theorem Bad.openA (h : Bad V K a b d c f e J) (k : Palette K a b d c f)
    (he : e ∈ J) (eb : e ≠ b) (ed : e ≠ d) (ha : a ∉ J) :
    Bad V K a b d c f e (insert a (J.erase e)) := by
  have hc := h.key.2.2.1
  have hf := h.key.2.2.2.1
  have ec : c ≠ e := by rintro rfl; contradiction
  have ef : f ≠ e := by rintro rfl; contradiction
  obtain ⟨P,x,y,z,w,v,t,u,H⟩ := h
  let s := H.sites
  have ne : e ≠ a := by rintro rfl; contradiction
  have hx := H.only a H.ka ne.symm
  have hl := step_link s.xy H.blank H.blocked H.ke H.ka hx H.my
  let Q := P.sweep x e a
  have keep : Keeps K P Q := by
    intro r s i hi
    exact sweep_fixed (fun eq => hi (eq.symm ▸ H.ke)) (fun eq => hi (eq.symm ▸ H.ka))
  have my : Q.miss y e := by unfold Q; rw [sweep_miss, if_neg (not_not.mpr hl)]; exact H.my
  have ea : Q.edge y z a := by unfold Q; rw [sweep_edge, if_neg (not_not.mpr hl)]; exact H.ea
  have mt := Mask.exclude ne hl s.xy s.xt s.yt (.inr hx) (.inl H.my) (.inl (H.absent _ he).1)
  have mu := Mask.exclude ne hl s.xy s.xu s.yu (.inr hx) (.inl H.my) (.inl (H.absent _ he).2)
  refine ⟨Q,x,y,z,w,v,t,u,⟨s,(fun g => H.blank (sweep_adj.mp g)),
    keep.transport (fun _ _ => sweep_adj) H.blocked,H.ke,H.ka,H.kb,H.kd,H.kc,H.kf,
    fun i hi he => sweep_at_x.mpr (H.only i hi he),my,ea,
    (sweep_fixed eb.symm k.ab.symm).mpr H.eb,(sweep_fixed ed.symm k.ad.symm).mpr H.ed,
    (sweep_fixed ec k.ac.symm).mpr H.ec,(sweep_fixed ef k.af.symm).mpr H.ef,?_,?_,?_,?_⟩⟩
  · refine H.cross.imp_right fun g => ?_
    unfold Q
    simpa only [sweep_miss, Equiv.swap_apply_of_ne_of_ne ec k.ac.symm,
      Equiv.swap_apply_of_ne_of_ne ef k.af.symm,ite_self] using g
  · rw [card_insert_of_not_mem (fun he => ha (mem_of_mem_erase he)),card_erase_add_one he]
    exact H.size
  · exact insert_subset H.ka ((erase_subset _ _).trans H.sub)
  · intro i hi
    unfold Q
    rw [sweep_miss,sweep_miss,if_pos mt,if_pos mu]
    rcases mem_insert.mp hi with rfl|hm
    · rw [Equiv.swap_apply_right]
      exact H.absent _ he
    obtain ⟨hi,hm⟩ := mem_erase.mp hm
    rw [Equiv.swap_apply_of_ne_of_ne hi (by rintro rfl; contradiction)]
    exact H.absent _ hm

theorem Bad.toC (h : Bad V K a b d c f e J) (k : Palette K a b d c f) (he : e ∈ J)
    (ed : e ≠ d) : Bad V K a b d c f c J := by
  have ne : e ≠ c := by rintro rfl; exact h.key.2.2.1 he
  have hh := h.move k.kc ne (.inl he)
  rw [Equiv.swap_apply_of_ne_of_ne h.key.1 k.ac,
    Equiv.swap_apply_of_ne_of_ne ed.symm k.dc] at hh
  rcases hh with ⟨hh,_⟩|hh
  · exact hh
  by_cases hb : b = e
  · rw [hb,Equiv.swap_apply_left] at hh
    exact (hh.key.2.1 rfl).elim
  rwa [Equiv.swap_apply_of_ne_of_ne hb k.bc] at hh

theorem Bad.toFresh (h : Bad V K a b d c f e J) (hp : p ∈ J)
    (pa : p ≠ a) (pb : p ≠ b) (pd : p ≠ d) (eb : e ≠ b) (ed : e ≠ d) :
    Bad V K a b d c f p J := by
  by_cases hn : e = p
  · exact hn ▸ h
  have hh := h.move (h.key.2.2.2.2.2.2.2.2 hp) hn (.inr hp)
  rw [Equiv.swap_apply_of_ne_of_ne h.key.1 pa.symm,
    Equiv.swap_apply_of_ne_of_ne ed.symm pd.symm,
    Equiv.swap_apply_of_ne_of_ne eb.symm pb.symm] at hh
  exact hh.elim And.left id

omit [Fintype V] in
theorem Palette.rev (k : Palette K a b d c f) : Palette K a d b f c :=
  ⟨k.ka,k.kd,k.kb,k.kf,k.kc,k.ad,k.ab,k.af,k.ac,k.bd.symm,k.df,k.dc,k.bf,k.bc,k.cf.symm⟩

theorem Bad.ready (h : Bad V K a b d c f e J) (k : Palette K a b d c f)
    (he : e ∈ J) :
    ∃ p ∈ J, p ≠ b ∧ p ≠ d ∧ Bad V K a b d c f p J := by
  obtain ⟨p,hp,pa,pb,pd⟩ := h.fresh
  refine ⟨p,hp,pb,pd,?_⟩
  by_cases hd : e = d
  · have h' := (h.rev.toC k.rev he (hd ▸ k.bd.symm)).rev
    exact h'.toFresh hp pa pb pd k.bf.symm k.df.symm
  exact (h.toC k he hd).toFresh hp pa pb pd k.bc.symm k.dc.symm

end V6.Arms
