import V6.FiveBase

namespace V6.Five
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {K : Finset (Fin D)} {x y z w t v u : V} {e a b c f d r s : Fin D}

omit [Fintype V] in
private theorem moveEdge (p : ∃ a ∈ K, P.edge y z a) (kc : c ∈ K) (kr : r ∈ K) (u : V) :
    ∃ a ∈ K, (P.change c r u).edge y z a := by
  obtain ⟨a,ka,ea⟩ := p
  by_cases l : P.link c r u y
  · refine ⟨_,Row.step_mem kc kr ka,?_⟩
    rwa [change_edge,if_pos l,Equiv.swap_apply_self]
  · exact ⟨a,ka,by rwa [change_edge,if_neg l]⟩

private theorem Base.move (h : Base G P K x y z e)
    (xu : x ≠ u) (yu : y ≠ u) (kc : c ∈ K) (kr : r ∈ K) (cr : c ≠ r)
    (m : P.miss u r) : Base G (P.change c r u) K x y z e := by
  refine ⟨h.crit, h.frame.transfer (fun _ _ => change_adj), h.ke, ?_, ?_, h.xz,
    moveEdge h.yz kc kr u, h.size, h.large⟩
  · intro i ki ne
    by_cases re : r = e
    · subst r
      have l := link_flip.mp (Row.step_link h.frame.B.ne h.frame.B.empty h.deny
        h.ke kc (h.only c kc cr) h.my)
      have n := Mask.exclude cr l h.frame.B.ne xu yu (.inl (h.only c kc cr)) (.inr h.my) (.inr m)
      exact Mask.away (h.only i ki ne) (fun g => n (link_symm g))
    exact (Arms.keepEnds h.deny h.frame.B.empty h.ke h.only h.my h.frame.B.ne
      xu yu kc kr re m).1 i ki ne
  · by_cases re : r = e
    · subst r
      have l := link_flip.mp (Row.step_link h.frame.B.ne h.frame.B.empty h.deny
        h.ke kc (h.only c kc cr) h.my)
      have n := Mask.exclude cr l h.frame.B.ne xu yu (.inl (h.only c kc cr)) (.inr h.my) (.inr m)
      exact Mask.away h.my (fun g => n (l.trans (link_symm g)))
    exact (Arms.keepEnds h.deny h.frame.B.empty h.ke h.only h.my h.frame.B.ne
      xu yu kc kr re m).2

private theorem Path.move (p : Path G P K x y z w t c)
    (kf : f ∈ K) (kr : r ∈ K) (g : (P.change f r u).edge w t c) :
    Path G (P.change f r u) K x y z w t c :=
  ⟨p.xw,p.yw,p.xt,p.yt,p.zt,moveEdge p.zw kf kr u,p.kc,g,p.low⟩

theorem uncharged (fork : Arms.ForkRule V D)
    (h : Base G P K x y z e) (p : Path G P K x y z w t c)
    (q : Path G P K x y z v u f) (wv : w ≠ v)
    (hr : r ∈ J K P t ∩ J K P u) (hs : s ∈ J K P t ∩ J K P u)
    (tr : ¬P.link c r t u) (_ur : ¬P.link f r u t)
    (_ts : ¬P.link c s t u) (us : ¬P.link f s u t) : r = s := by
  by_contra rs
  obtain ⟨_,cf,_⟩ := lowFork fork h p q wv
  obtain ⟨kr,rt⟩ := mem_J.mp (mem_inter.mp hr).1
  have ru := (mem_J.mp (mem_inter.mp hr).2).2
  obtain ⟨ks,st⟩ := mem_J.mp (mem_inter.mp hs).1
  have su := (mem_J.mp (mem_inter.mp hs).2).2
  have cr : c ≠ r := fun eq => rt ⟨_,eq ▸ P.symm p.ec⟩
  have cs : c ≠ s := fun eq => st ⟨_,eq ▸ P.symm p.ec⟩
  have fr : f ≠ r := fun eq => ru ⟨_,eq ▸ P.symm q.ec⟩
  have fs : f ≠ s := fun eq => su ⟨_,eq ▸ P.symm q.ec⟩
  let Q := P.change c r u
  let R := Q.change f s t
  have g : Base G Q K x y z e := h.move q.xt q.yt p.kc kr cr ru
  have p' : Path G Q K x y z w t c := by
    refine p.move p.kc kr (Q.symm ?_)
    unfold Q
    rw [change_edge,if_neg (show ¬ P.link c r u t from fun g' => tr (link_symm g'))]
    exact P.symm p.ec
  have q' : Path G Q K x y z v u f := q.move p.kc kr ((Arms.untouched cf.symm fr).mpr q.ec)
  have mst : Q.miss t s := Mask.unchanged st cs.symm (Ne.symm rs)
  have g' : Base G R K x y z e := g.move p.xt p.yt q.kc ks fs mst
  have p'' : Path G R K x y z w t c := p'.move q.kc ks ((Arms.untouched cf cs).mpr p'.ec)
  have q'' : Path G R K x y z v u f := by
    refine q'.move q.kc ks (R.symm ?_)
    have nt : ¬Q.link f s t u := fun g'' =>
      us (link_symm ((Arms.sameLink cf.symm fr cs.symm (Ne.symm rs)).mp g''))
    unfold R
    rw [change_edge,if_neg nt]
    exact Q.symm q'.ec
  have mt : R.miss t f := Mask.left mst .refl
  have mu : R.miss u c := Mask.unchanged (Mask.left ru .refl) cf cs
  exact (lowFork fork g' p'' q'' wv).2.2.elim mt mu

end
end V6.Five
