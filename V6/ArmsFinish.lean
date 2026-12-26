import V6.ArmsGame
import V6.ArmsSetup
import V6.ArmsMove

namespace V6.Arms
variable {V : Type} {D : ℕ} {K J : Finset (Fin D)} {a b d c f : Fin D}

theorem Bad.finish [Fintype V] (h : Bad V K a b d c f c J) (k : Palette K a b d c f)
    (ha : a ∈ J) (hb : b ∈ J) (hd : d ∈ J) : False := by
  obtain ⟨P,x,y,z,w,v,t,u,H⟩ := h
  obtain ⟨Q,hQ,xa,xb,xd,xf,ya,yc,za,zb,zd,wb,wc,vd,vf⟩ :=
    setup H.sites k H.blank H.blocked H.only H.my H.ea H.eb H.ed H.ec H.ef
      (H.absent a ha).1 (H.absent b hb).1 (H.absent d hd).1
      (H.absent a ha).2 (H.absent b hb).2 (H.absent d hd).2 H.cross
  exact game9 H.sites k hQ xa xb xd xf ya yc za zb zd wb wc vd vf

end V6.Arms
