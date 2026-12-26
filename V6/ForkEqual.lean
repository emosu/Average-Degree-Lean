import V6.ForkBlock
import V6.ForkSetup
namespace V6.Arms
open Color Row
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {K : Finset (Fin D)}
  {x y z w v t u : V} {a b d c i j f : Fin D}


theorem paintState {S : V → Prop} (h : EndState K P x y z w v t u a b d c c)
    (ki : i ∈ K) (kj : j ∈ K) (H : Closed P i j S)
    (ta : (tint P i j S H).miss t a) (tb : (tint P i j S H).miss t b) (td : (tint P i j S H).miss t d) (tc : (tint P i j S H).miss t c)
    (ua : (tint P i j S H).miss u a) (ub : (tint P i j S H).miss u b) (ud : (tint P i j S H).miss u d) (uc : (tint P i j S H).miss u c) :
    EndState K (tint P i j S H) x y z w v t u a b d c c :=
  ⟨h.denied.paint ki kj H,ta,tb,td,tc,tc,ua,ub,ud,uc,uc⟩

variable [Fintype V]
/- The four colors are a,b,d,c. The two arms end with the same color c.
In state two, choices for (a,c) can be reused after changing (b,d)
because the two pairs are disjoint. -/
theorem three (s : Sites x y z w v t u) (k : Quad K a b d c)
    (h : EndState K P x y z w v t u a b d c c)
    (xa : P.miss x a) (xb : P.miss x b) (xc : P.miss x c) (ya : P.miss y a) (yb : P.miss y b) (za : P.miss z a) (zb : P.miss z b) (zd : P.miss z d) (wc : P.miss w c) (wd : P.miss w d) (vc : P.miss v c) (vd : P.miss v d) : False := by
  obtain ⟨S,H,sy,hh⟩ := block4 k.ac s.yz s.yw s.yv s.zw s.zv s.wv (.inl ya) (.inl za) (.inr wc) (.inr vc)
  rcases hh with ⟨sz,sw,sv⟩ | ⟨sz,sw,sv⟩ | ⟨sz,sw,sv⟩
  · exact (h.denied.paint k.ka k.kc H) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c b c d d c k.kc k.kb k.kc k.kd k.kd k.kc
      k.bc.symm k.bc k.bd k.dc.symm k.dc.symm k.dc k.dc
      (twice xa xc).2 (switchJ ya sy) (unchanged yb k.ab.symm k.bc) (unchanged zb k.ab.symm k.bc) (switchJ za sz) (still wc sw) (unchanged zd k.ad.symm k.dc) (unchanged vd k.ad.symm k.dc) (unchanged wd k.ad.symm k.dc) (unchanged h.td k.ad.symm k.dc) (still vc sv) (twice h.ua h.uc).2
  · exact (h.denied.paint k.ka k.kc H) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c b a d d c k.kc k.kb k.ka k.kd k.kd k.kc
      k.bc.symm k.ab.symm k.bd k.ad k.ad k.dc k.dc
      (twice xa xc).2 (switchJ ya sy) (unchanged yb k.ab.symm k.bc) (unchanged zb k.ab.symm k.bc) (still za sz) (switchI wc sw) (unchanged zd k.ad.symm k.dc) (unchanged vd k.ad.symm k.dc) (unchanged wd k.ad.symm k.dc) (unchanged h.td k.ad.symm k.dc) (still vc sv) (twice h.ua h.uc).2
  · exact (h.denied.paint k.ka k.kc H) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c b d a c d k.kc k.kb k.kd k.ka k.kc k.kd
      k.bc.symm k.bd k.ab.symm k.ad.symm k.dc k.ad k.dc.symm
      (twice xa xc).2 (switchJ ya sy) (unchanged yb k.ab.symm k.bc) (unchanged zb k.ab.symm k.bc) (unchanged zd k.ad.symm k.dc) (unchanged wd k.ad.symm k.dc) (still za sz) (switchI vc sv) (still wc sw) (twice h.ta h.tc).2 (unchanged vd k.ad.symm k.dc) (unchanged h.ud k.ad.symm k.dc)

theorem four (s : Sites x y z w v t u) (k : Quad K a b d c)
    (h : EndState K P x y z w v t u a b d c c)
    (xa : P.miss x a) (xb : P.miss x b) (xc : P.miss x c) (ya : P.miss y a) (yb : P.miss y b) (za : P.miss z a) (zb : P.miss z b) (zd : P.miss z d) (wb : P.miss w b) (wc : P.miss w c) (vb : P.miss v b) (vc : P.miss v c) : False := by
  obtain ⟨S,H,sx,hh⟩ := block4 k.dc.symm s.xz s.xw s.xv s.zw s.zv s.wv (.inl xc) (.inr zd) (.inl wc) (.inl vc)
  rcases hh with ⟨sz,sw,sv⟩ | ⟨sz,sw,sv⟩ | ⟨sz,sw,sv⟩
  · exact (h.denied.paint k.kc k.kd H) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      b a b c c b k.kb k.ka k.kb k.kc k.kc k.kb
      k.ab.symm k.ab k.ac k.bc k.bc k.bc.symm k.bc.symm
      (unchanged xb k.bc k.bd) (unchanged yb k.bc k.bd) (unchanged ya k.ac k.ad) (unchanged za k.ac k.ad) (unchanged zb k.bc k.bd) (unchanged wb k.bc k.bd) (switchI zd sz) (still vc sv) (still wc sw) (twice h.tc h.td).1 (unchanged vb k.bc k.bd) (unchanged h.ub k.bc k.bd)
  · exact (h.denied.paint k.kc k.kd H) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      b a d b b c k.kb k.ka k.kd k.kb k.kb k.kc
      k.ab.symm k.ad k.ab k.bd.symm k.bd.symm k.bc k.bc
      (unchanged xb k.bc k.bd) (unchanged yb k.bc k.bd) (unchanged ya k.ac k.ad) (unchanged za k.ac k.ad) (still zd sz) (switchJ wc sw) (unchanged zb k.bc k.bd) (unchanged vb k.bc k.bd) (unchanged wb k.bc k.bd) (unchanged h.tb k.bc k.bd) (still vc sv) (twice h.uc h.ud).1
  · exact (h.denied.paint k.kc k.kd H) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      b a b d c b k.kb k.ka k.kb k.kd k.kc k.kb
      k.ab.symm k.ab k.ad k.bd k.bc k.bd.symm k.bc.symm
      (unchanged xb k.bc k.bd) (unchanged yb k.bc k.bd) (unchanged ya k.ac k.ad) (unchanged za k.ac k.ad) (unchanged zb k.bc k.bd) (unchanged wb k.bc k.bd) (still zd sz) (switchJ vc sv) (still wc sw) (twice h.tc h.td).1 (unchanged vb k.bc k.bd) (unchanged h.ub k.bc k.bd)

theorem five (s : Sites x y z w v t u) (k : Quad K a b d c)
    (h : EndState K P x y z w v t u a b d c c)
    (xa : P.miss x a) (xb : P.miss x b) (xc : P.miss x c) (ya : P.miss y a) (yd : P.miss y d) (za : P.miss z a) (zb : P.miss z b) (zd : P.miss z d) (wb : P.miss w b) (wc : P.miss w c) (vc : P.miss v c) (vd : P.miss v d) {S : V → Prop}
    (H : Closed P a c S) (sy : S y) (sz : ¬ S z) (sw : ¬ S w) (sv : S v) : False := by
  exact (h.denied.paint k.ka k.kc H) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c d b a c d k.kc k.kd k.kb k.ka k.kc k.kd
      k.dc.symm k.bd.symm k.ad.symm k.ab.symm k.bc k.ad k.dc.symm
      (twice xa xc).2 (switchJ ya sy) (unchanged yd k.ad.symm k.dc) (unchanged zd k.ad.symm k.dc) (unchanged zb k.ab.symm k.bc) (unchanged wb k.ab.symm k.bc) (still za sz) (switchI vc sv) (still wc sw) (twice h.ta h.tc).2 (unchanged vd k.ad.symm k.dc) (unchanged h.ud k.ad.symm k.dc)

theorem two (s : Sites x y z w v t u) (k : Quad K a b d c)
    (h : EndState K P x y z w v t u a b d c c)
    (xa : P.miss x a) (xc : P.miss x c) (xd : P.miss x d) (ya : P.miss y a) (yb : P.miss y b) (za : P.miss z a) (zb : P.miss z b) (zd : P.miss z d) (wb : P.miss w b) (wc : P.miss w c) (vc : P.miss v c) (vd : P.miss v d) : False := by
  obtain ⟨S,H,sy,hh⟩ := block4 k.ac s.yz s.yw s.yv s.zw s.zv s.wv (.inl ya) (.inl za) (.inr wc) (.inr vc)
  rcases hh with ⟨sz,sw,sv⟩ | ⟨sz,sw,sv⟩ | ⟨sz,sw,sv⟩
  · exact (h.denied.paint k.ka k.kc H) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c b c d b c k.kc k.kb k.kc k.kd k.kb k.kc
      k.bc.symm k.bc k.bd k.dc.symm k.bc.symm k.dc k.bc
      (twice xa xc).2 (switchJ ya sy) (unchanged yb k.ab.symm k.bc) (unchanged zb k.ab.symm k.bc) (switchJ za sz) (still wc sw) (unchanged zd k.ad.symm k.dc) (unchanged vd k.ad.symm k.dc) (unchanged wb k.ab.symm k.bc) (unchanged h.tb k.ab.symm k.bc) (still vc sv) (twice h.ua h.uc).2
  · exact (h.denied.paint k.ka k.kc H) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c b a d b c k.kc k.kb k.ka k.kd k.kb k.kc
      k.bc.symm k.ab.symm k.bd k.ad k.ab k.dc k.bc
      (twice xa xc).2 (switchJ ya sy) (unchanged yb k.ab.symm k.bc) (unchanged zb k.ab.symm k.bc) (still za sz) (switchI wc sw) (unchanged zd k.ad.symm k.dc) (unchanged vd k.ad.symm k.dc) (unchanged wb k.ab.symm k.bc) (unchanged h.tb k.ab.symm k.bc) (still vc sv) (twice h.ua h.uc).2
  have ay := sy
  have az := sz
  have aw := sw
  have av := sv

  obtain ⟨B,G,sx,hh⟩ := block4 k.bd s.xy s.xw s.xv s.yw s.yv s.wv (.inr xd) (.inl yb) (.inl wb) (.inr vd)
  have ac : Closed (tint P b d B G) a c S := by
    intro r s hh
    apply H
    simpa only [pair, tint, repaint, Equiv.swap_apply_of_ne_of_ne k.ab k.ad,
      Equiv.swap_apply_of_ne_of_ne k.bc.symm k.dc.symm, ite_self] using hh
  rcases hh with ⟨sy,sw,sv⟩ | ⟨sy,sw,sv⟩ | ⟨sy,sw,sv⟩
  · exact five s k (paintState h k.kb k.kd G (unchanged h.ta k.ab k.ad) (twice h.tb h.td).1 (twice h.tb h.td).2 (unchanged h.tc k.bc.symm k.dc.symm) (unchanged h.ua k.ab k.ad) (twice h.ub h.ud).1 (twice h.ub h.ud).2 (unchanged h.uc k.bc.symm k.dc.symm))
      (unchanged xa k.ab k.ad) (switchI xd sx) (unchanged xc k.bc.symm k.dc.symm) (unchanged ya k.ab k.ad) (switchJ yb sy) (unchanged za k.ab k.ad) (twice zb zd).1 (twice zb zd).2 (still wb sw) (unchanged wc k.bc.symm k.dc.symm) (unchanged vc k.bc.symm k.dc.symm) (still vd sv) ac ay az aw av
  · exact three s k (paintState h k.kb k.kd G (unchanged h.ta k.ab k.ad) (twice h.tb h.td).1 (twice h.tb h.td).2 (unchanged h.tc k.bc.symm k.dc.symm) (unchanged h.ua k.ab k.ad) (twice h.ub h.ud).1 (twice h.ub h.ud).2 (unchanged h.uc k.bc.symm k.dc.symm))
      (unchanged xa k.ab k.ad) (switchI xd sx) (unchanged xc k.bc.symm k.dc.symm) (unchanged ya k.ab k.ad) (still yb sy) (unchanged za k.ab k.ad) (twice zb zd).1 (twice zb zd).2 (unchanged wc k.bc.symm k.dc.symm) (switchJ wb sw) (unchanged vc k.bc.symm k.dc.symm) (still vd sv)
  · exact four s k (paintState h k.kb k.kd G (unchanged h.ta k.ab k.ad) (twice h.tb h.td).1 (twice h.tb h.td).2 (unchanged h.tc k.bc.symm k.dc.symm) (unchanged h.ua k.ab k.ad) (twice h.ub h.ud).1 (twice h.ub h.ud).2 (unchanged h.uc k.bc.symm k.dc.symm))
      (unchanged xa k.ab k.ad) (switchI xd sx) (unchanged xc k.bc.symm k.dc.symm) (unchanged ya k.ab k.ad) (still yb sy) (unchanged za k.ab k.ad) (twice zb zd).1 (twice zb zd).2 (still wb sw) (unchanged wc k.bc.symm k.dc.symm) (switchI vd sv) (unchanged vc k.bc.symm k.dc.symm)

theorem one (s : Sites x y z w v t u) (k : Quad K a b d c)
    (h : EndState K P x y z w v t u a b d c c)
    (xa : P.miss x a) (xb : P.miss x b) (xd : P.miss x d) (ya : P.miss y a) (yc : P.miss y c) (za : P.miss z a) (zb : P.miss z b) (zd : P.miss z d) (wb : P.miss w b) (wc : P.miss w c) (vc : P.miss v c) (vd : P.miss v d) : False := by
  obtain ⟨S,H,sx,hh⟩ := block4 k.bc s.xy s.xz s.xv s.yz s.yv s.zv (.inl xb) (.inr yc) (.inl zb) (.inr vc)
  rcases hh with ⟨sy,sz,sv⟩ | ⟨sy,sz,sv⟩ | ⟨sy,sz,sv⟩
  · exact two s k (paintState h k.kb k.kc H (unchanged h.ta k.ab k.ac) (twice h.tb h.tc).1 (unchanged h.td k.bd.symm k.dc) (twice h.tb h.tc).2 (unchanged h.ua k.ab k.ac) (twice h.ub h.uc).1 (unchanged h.ud k.bd.symm k.dc) (twice h.ub h.uc).2)
      (unchanged xa k.ab k.ac) (switchJ xb sx) (unchanged xd k.bd.symm k.dc) (unchanged ya k.ab k.ac) (switchI yc sy) (unchanged za k.ab k.ac) (still zb sz) (unchanged zd k.bd.symm k.dc) (twice wb wc).1 (twice wb wc).2 (still vc sv) (unchanged vd k.bd.symm k.dc)
  · exact (h.denied.paint k.kb k.kc H) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c a c d b c k.kc k.ka k.kc k.kd k.kb k.kc
      k.ac.symm k.ac k.ad k.dc.symm k.bc.symm k.dc k.bc
      (switchJ xb sx) (still yc sy) (unchanged ya k.ab k.ac) (unchanged za k.ab k.ac) (switchJ zb sz) (twice wb wc).2 (unchanged zd k.bd.symm k.dc) (unchanged vd k.bd.symm k.dc) (twice wb wc).1 (twice h.tb h.tc).1 (still vc sv) (twice h.ub h.uc).2
  · exact (h.denied.paint k.kb k.kc H) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c a b d c b k.kc k.ka k.kb k.kd k.kc k.kb
      k.ac.symm k.ab k.ad k.bd k.bc k.bd.symm k.bc.symm
      (switchJ xb sx) (still yc sy) (unchanged ya k.ab k.ac) (unchanged za k.ab k.ac) (still zb sz) (twice wb wc).1 (unchanged zd k.bd.symm k.dc) (unchanged vd k.bd.symm k.dc) (twice wb wc).2 (twice h.tb h.tc).2 (switchI vc sv) (twice h.ub h.uc).1


theorem equalFinish (s : Sites x y z w v t u) (bl : ¬ P.adj x y) (hn : ¬ Row.Completes K P x y)
    (ka : a ∈ K) (kb : b ∈ K) (kd : d ∈ K) (kc : c ∈ K)
    (only : ∀ i ∈ K, i ≠ c → P.miss x i) (my : P.miss y c)
    (ea : P.edge y z a) (eb : P.edge z w b) (ed : P.edge z v d)
    (ec : P.edge w t c) (ef : P.edge v u c)
    (ta : P.miss t a) (tb : P.miss t b) (td : P.miss t d)
    (ua : P.miss u a) (ub : P.miss u b) (ud : P.miss u d) : False := by
  have k : Quad K a b d c := by
    refine ⟨ka,kb,kd,kc,?_,?_,?_,?_,?_,?_⟩
    · rintro rfl; exact s.yw (P.det (P.symm ea) eb)
    · rintro rfl; exact s.yv (P.det (P.symm ea) ed)
    · rintro rfl; exact my ⟨_,ea⟩
    · rintro rfl; exact s.wv (P.det eb ed)
    · rintro rfl; exact s.zt (P.det (P.symm eb) ec)
    · rintro rfl; exact s.zu (P.det (P.symm ed) ef)
  obtain ⟨Q,h,xa,xb,xd,ya,yc,za,zb,zd,wb,wc,vd,vc⟩ :=
    setupSame s k bl hn only my ea eb ed ec ef ta tb td ua ub ud
  exact one s k h xa xb xd ya yc za zb zd wb wc vc vd

end
end V6.Arms
