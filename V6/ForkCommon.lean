import V6.ForkNormalize
import V6.ForkEqual

namespace V6.Fork
open Color Arms
variable {V : Type} [Fintype V] {D : ℕ} {K J : Finset (Fin D)} {a b d c f e : Fin D}

theorem Bad.finish (h : Bad V K a b d c f c J)
    (ha : a ∈ J) (hb : b ∈ J) (hd : d ∈ J) : False := by
  by_cases cf : c = f
  · subst f
    obtain ⟨P,x,y,z,w,v,t,u,H⟩ := h
    exact equalFinish H.sites H.blank H.blocked H.ka H.kb H.kd H.kc H.only H.my
      H.ea H.eb H.ed H.ec H.ef (H.absent a ha).1 (H.absent b hb).1 (H.absent d hd).1
      (H.absent a ha).2 (H.absent b hb).2 (H.absent d hd).2
  exact h.distinctLast ha hb hd cf

theorem impossible (h : Bad V K a b d c f e J) : False := by
  obtain ⟨A,B,M,C,F,E,g,s⟩ := h.maximize
  have ha := g.first s
  have hb := g.arm s
  have hd := g.rev.arm s.rev
  rcases g.position s ha hb hd with h' | h'
  · exact h'.finish ha hb hd
  · exact h'.rev.finish ha hd hb

end V6.Fork

namespace V6.Arms

/-- V6 Lemma 3.3 for either size of the common missing set. -/
theorem lemma_3_3 {V : Type} [Fintype V] {D : ℕ} : ForkRule V D := by
  intro K P x y z w v t u a b d c f e s bl hn ke ka kb kd kc kf hx hy ea eb ed ec ef
    J size sub abs small
  have deny (bad : c = f ∨ t = u ∨ P.miss t f ∧ P.miss u c) : False :=
    Fork.impossible (V := V) (K := K) (a := a) (b := b) (d := d) (c := c)
      (f := f) (e := e) (J := J) ⟨P,x,y,z,w,v,t,u,⟨s,bl,hn,ke,ka,kb,kd,kc,kf,hx,
        hy,ea,eb,ed,ec,ef,bad,small,size,sub,abs⟩⟩
  refine ⟨fun he => deny (.inr (.inl he)), fun he => deny (.inl he), ?_⟩
  by_contra! hh
  exact deny (.inr (.inr hh))

end V6.Arms
