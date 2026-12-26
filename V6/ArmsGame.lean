import V6.ArmsBase

/-!
Completion on five vertices after erasing the two arms. For each of the
nine interchanges there are three specified endpoints. At least one of
them can be changed without changing the other two.
-/
namespace V6.Arms
open Color Color.Mask
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {K : Finset (Fin D)}
  {x y z w v t u : V} {a b d c f : Fin D}


theorem game1 (s : Sites x y z w v t u) (k : Palette K a b d c f)
    (h : EndState K P x y z w v t u a b d c f)
    (xa : P.miss x a) (xd : P.miss x d) (xc : P.miss x c) (xf : P.miss x f)
    (yd : P.miss y d) (yc : P.miss y c)
    (za : P.miss z a) (zb : P.miss z b) (zc : P.miss z c)
    (wb : P.miss w b) (wc : P.miss w c)
    (vb : P.miss v b) (vd : P.miss v d) : False := by
  rcases triple k.ad s.yz s.yv s.zv (.inr yd) (.inl za) (.inr vd)
    with ⟨hz,hv⟩ | ⟨hy,hv⟩ | ⟨hy,hz⟩
  · exact (h.denied.swap k.ka k.kd y) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c a c b b d k.kc k.ka k.kc k.kb k.kb k.kd
      k.ac.symm k.ac k.ab k.bc.symm k.bc.symm k.bd k.bd
      (unchanged xc k.ac.symm k.dc.symm) (unchanged yc k.ac.symm k.dc.symm) (left yd .refl) (away za hz)
      (unchanged zc k.ac.symm k.dc.symm) (unchanged wc k.ac.symm k.dc.symm) (unchanged zb k.ab.symm k.bd) (unchanged vb k.ab.symm k.bd)
      (unchanged wb k.ab.symm k.bd) (unchanged h.tb k.ab.symm k.bd) (away vd hv) (both h.ua h.ud).2
  · exact (h.denied.swap k.ka k.kd z) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      d c b d c b k.kd k.kc k.kb k.kd k.kc k.kb
      k.dc k.bc.symm k.dc.symm k.bd k.bc k.bd.symm k.bc.symm
      (both xa xd).2 (away yd hy) (unchanged yc k.ac.symm k.dc.symm) (unchanged zc k.ac.symm k.dc.symm)
      (unchanged zb k.ab.symm k.bd) (unchanged wb k.ab.symm k.bd) (right za .refl) (away vd hv)
      (unchanged wc k.ac.symm k.dc.symm) (unchanged h.tc k.ac.symm k.dc.symm) (unchanged vb k.ab.symm k.bd) (unchanged h.ub k.ab.symm k.bd)
  · exact (h.denied.swap k.ka k.kd v) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      d c b a c b k.kd k.kc k.kb k.ka k.kc k.kb
      k.dc k.bc.symm k.ac.symm k.ab.symm k.bc k.ab k.bc.symm
      (both xa xd).2 (away yd hy) (unchanged yc k.ac.symm k.dc.symm) (unchanged zc k.ac.symm k.dc.symm)
      (unchanged zb k.ab.symm k.bd) (unchanged wb k.ab.symm k.bd) (away za hz) (left vd .refl)
      (unchanged wc k.ac.symm k.dc.symm) (unchanged h.tc k.ac.symm k.dc.symm) (unchanged vb k.ab.symm k.bd) (unchanged h.ub k.ab.symm k.bd)


theorem game2 (s : Sites x y z w v t u) (k : Palette K a b d c f)
    (h : EndState K P x y z w v t u a b d c f)
    (xb : P.miss x b) (xd : P.miss x d) (xc : P.miss x c) (xf : P.miss x f)
    (yd : P.miss y d) (yc : P.miss y c)
    (za : P.miss z a) (zb : P.miss z b) (zc : P.miss z c)
    (wb : P.miss w b) (wc : P.miss w c)
    (vb : P.miss v b) (vd : P.miss v d) : False := by
  rcases triple k.ab s.xw s.xv s.wv (.inr xb) (.inr wb) (.inr vb)
    with ⟨hw,hv⟩ | ⟨hx,hv⟩ | ⟨hx,hw⟩
  · exact game1 s k ⟨(h.denied.swap k.ka k.kb x),
      (both h.ta h.tb).1, (both h.ta h.tb).2, (unchanged h.td k.ad.symm k.bd.symm), (unchanged h.tc k.ac.symm k.bc.symm), (unchanged h.tf k.af.symm k.bf.symm),
      (both h.ua h.ub).1, (both h.ua h.ub).2, (unchanged h.ud k.ad.symm k.bd.symm), (unchanged h.uc k.ac.symm k.bc.symm), (unchanged h.uf k.af.symm k.bf.symm)⟩
      (left xb .refl) (unchanged xd k.ad.symm k.bd.symm) (unchanged xc k.ac.symm k.bc.symm) (unchanged xf k.af.symm k.bf.symm)
      (unchanged yd k.ad.symm k.bd.symm) (unchanged yc k.ac.symm k.bc.symm)
      (both za zb).1 (both za zb).2 (unchanged zc k.ac.symm k.bc.symm)
      (away wb hw) (unchanged wc k.ac.symm k.bc.symm)
      (away vb hv) (unchanged vd k.ad.symm k.bd.symm)
  · exact (h.denied.swap k.ka k.kb w) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      d c a b c d k.kd k.kc k.ka k.kb k.kc k.kd
      k.dc k.ac.symm k.bc.symm k.ab k.ac k.bd k.dc.symm
      (unchanged xd k.ad.symm k.bd.symm) (unchanged yd k.ad.symm k.bd.symm) (unchanged yc k.ac.symm k.bc.symm) (unchanged zc k.ac.symm k.bc.symm)
      (both za zb).1 (left wb .refl) (both za zb).2 (away vb hv)
      (unchanged wc k.ac.symm k.bc.symm) (unchanged h.tc k.ac.symm k.bc.symm) (unchanged vd k.ad.symm k.bd.symm) (unchanged h.ud k.ad.symm k.bd.symm)
  · exact (h.denied.swap k.ka k.kb v) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      d c b a c d k.kd k.kc k.kb k.ka k.kc k.kd
      k.dc k.bc.symm k.ac.symm k.ab.symm k.bc k.ad k.dc.symm
      (unchanged xd k.ad.symm k.bd.symm) (unchanged yd k.ad.symm k.bd.symm) (unchanged yc k.ac.symm k.bc.symm) (unchanged zc k.ac.symm k.bc.symm)
      (both za zb).2 (away wb hw) (both za zb).1 (left vb .refl)
      (unchanged wc k.ac.symm k.bc.symm) (unchanged h.tc k.ac.symm k.bc.symm) (unchanged vd k.ad.symm k.bd.symm) (unchanged h.ud k.ad.symm k.bd.symm)


theorem game3 (s : Sites x y z w v t u) (k : Palette K a b d c f)
    (h : EndState K P x y z w v t u a b d c f)
    (xa : P.miss x a) (xb : P.miss x b) (xd : P.miss x d) (xf : P.miss x f)
    (yd : P.miss y d) (yc : P.miss y c)
    (za : P.miss z a) (zb : P.miss z b) (zc : P.miss z c)
    (wb : P.miss w b) (wc : P.miss w c)
    (vb : P.miss v b) (vd : P.miss v d) : False := by
  rcases triple k.ac s.xy s.xw s.yw (.inl xa) (.inr yc) (.inr wc)
    with ⟨hy,hw⟩ | ⟨hx,hw⟩ | ⟨hx,hy⟩
  · exact game2 s k ⟨(h.denied.swap k.ka k.kc x),
      (both h.ta h.tc).1, (unchanged h.tb k.ab.symm k.bc), (unchanged h.td k.ad.symm k.dc), (both h.ta h.tc).2, (unchanged h.tf k.af.symm k.cf.symm),
      (both h.ua h.uc).1, (unchanged h.ub k.ab.symm k.bc), (unchanged h.ud k.ad.symm k.dc), (both h.ua h.uc).2, (unchanged h.uf k.af.symm k.cf.symm)⟩
      (unchanged xb k.ab.symm k.bc) (unchanged xd k.ad.symm k.dc) (right xa .refl) (unchanged xf k.af.symm k.cf.symm)
      (unchanged yd k.ad.symm k.dc) (away yc hy)
      (both za zc).1 (unchanged zb k.ab.symm k.bc) (both za zc).2
      (unchanged wb k.ab.symm k.bc) (away wc hw)
      (unchanged vb k.ab.symm k.bc) (unchanged vd k.ad.symm k.dc)
  · exact (h.denied.swap k.ka k.kc y) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      d a c b b d k.kd k.ka k.kc k.kb k.kb k.kd
      k.ad.symm k.ac k.ab k.bc.symm k.bc.symm k.bd k.bd
      (unchanged xd k.ad.symm k.dc) (unchanged yd k.ad.symm k.dc) (left yc .refl) (both za zc).1
      (both za zc).2 (away wc hw) (unchanged zb k.ab.symm k.bc) (unchanged vb k.ab.symm k.bc)
      (unchanged wb k.ab.symm k.bc) (unchanged h.tb k.ab.symm k.bc) (unchanged vd k.ad.symm k.dc) (unchanged h.ud k.ad.symm k.dc)
  · exact (h.denied.swap k.ka k.kc w) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      d c a b b d k.kd k.kc k.ka k.kb k.kb k.kd
      k.dc k.ac.symm k.bc.symm k.ab k.ab k.bd k.bd
      (unchanged xd k.ad.symm k.dc) (unchanged yd k.ad.symm k.dc) (away yc hy) (both za zc).2
      (both za zc).1 (left wc .refl) (unchanged zb k.ab.symm k.bc) (unchanged vb k.ab.symm k.bc)
      (unchanged wb k.ab.symm k.bc) (unchanged h.tb k.ab.symm k.bc) (unchanged vd k.ad.symm k.dc) (unchanged h.ud k.ad.symm k.dc)


theorem game4 (s : Sites x y z w v t u) (k : Palette K a b d c f)
    (h : EndState K P x y z w v t u a b d c f)
    (xa : P.miss x a) (xb : P.miss x b) (xd : P.miss x d) (xf : P.miss x f)
    (ya : P.miss y a) (yc : P.miss y c)
    (za : P.miss z a) (zb : P.miss z b) (zc : P.miss z c)
    (wb : P.miss w b) (wc : P.miss w c)
    (vb : P.miss v b) (vd : P.miss v d) : False := by
  rcases triple k.ad s.yz s.yv s.zv (.inl ya) (.inl za) (.inr vd)
    with ⟨hz,hv⟩ | ⟨hy,hv⟩ | ⟨hy,hz⟩
  · exact game3 s k ⟨(h.denied.swap k.ka k.kd y),
      (both h.ta h.td).1, (unchanged h.tb k.ab.symm k.bd), (both h.ta h.td).2, (unchanged h.tc k.ac.symm k.dc.symm), (unchanged h.tf k.af.symm k.df.symm),
      (both h.ua h.ud).1, (unchanged h.ub k.ab.symm k.bd), (both h.ua h.ud).2, (unchanged h.uc k.ac.symm k.dc.symm), (unchanged h.uf k.af.symm k.df.symm)⟩
      (both xa xd).1 (unchanged xb k.ab.symm k.bd) (both xa xd).2 (unchanged xf k.af.symm k.df.symm)
      (right ya .refl) (unchanged yc k.ac.symm k.dc.symm)
      (away za hz) (unchanged zb k.ab.symm k.bd) (unchanged zc k.ac.symm k.dc.symm)
      (unchanged wb k.ab.symm k.bd) (unchanged wc k.ac.symm k.dc.symm)
      (unchanged vb k.ab.symm k.bd) (away vd hv)
  · exact (h.denied.swap k.ka k.kd z) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      a c b d c b k.ka k.kc k.kb k.kd k.kc k.kb
      k.ac k.bc.symm k.dc.symm k.bd k.bc k.bd.symm k.bc.symm
      (both xa xd).1 (away ya hy) (unchanged yc k.ac.symm k.dc.symm) (unchanged zc k.ac.symm k.dc.symm)
      (unchanged zb k.ab.symm k.bd) (unchanged wb k.ab.symm k.bd) (right za .refl) (away vd hv)
      (unchanged wc k.ac.symm k.dc.symm) (unchanged h.tc k.ac.symm k.dc.symm) (unchanged vb k.ab.symm k.bd) (unchanged h.ub k.ab.symm k.bd)
  · exact (h.denied.swap k.ka k.kd v) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      a c b a c b k.ka k.kc k.kb k.ka k.kc k.kb
      k.ac k.bc.symm k.ac.symm k.ab.symm k.bc k.ab k.bc.symm
      (both xa xd).1 (away ya hy) (unchanged yc k.ac.symm k.dc.symm) (unchanged zc k.ac.symm k.dc.symm)
      (unchanged zb k.ab.symm k.bd) (unchanged wb k.ab.symm k.bd) (away za hz) (left vd .refl)
      (unchanged wc k.ac.symm k.dc.symm) (unchanged h.tc k.ac.symm k.dc.symm) (unchanged vb k.ab.symm k.bd) (unchanged h.ub k.ab.symm k.bd)


theorem game5 (s : Sites x y z w v t u) (k : Palette K a b d c f)
    (h : EndState K P x y z w v t u a b d c f)
    (xa : P.miss x a) (xb : P.miss x b) (xd : P.miss x d) (xf : P.miss x f)
    (ya : P.miss y a) (yc : P.miss y c)
    (za : P.miss z a) (zb : P.miss z b) (zc : P.miss z c)
    (wb : P.miss w b) (wc : P.miss w c)
    (vd : P.miss v d) (vc : P.miss v c) : False := by
  rcases triple k.bc s.xy s.xv s.yv (.inl xb) (.inr yc) (.inr vc)
    with ⟨hy,hv⟩ | ⟨hx,hv⟩ | ⟨hx,hy⟩
  · exact (h.denied.swap k.kb k.kc x) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c a b c c d k.kc k.ka k.kb k.kc k.kc k.kd
      k.ac.symm k.ab k.ac k.bc k.bc k.dc.symm k.dc.symm
      (right xb .refl) (away yc hy) (unchanged ya k.ab k.ac) (unchanged za k.ab k.ac)
      (both zb zc).1 (both wb wc).1 (both zb zc).2 (away vc hv)
      (both wb wc).2 (both h.tb h.tc).2 (unchanged vd k.bd.symm k.dc) (unchanged h.ud k.bd.symm k.dc)
  · exact (h.denied.swap k.kb k.kc y) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      b a b c c d k.kb k.ka k.kb k.kc k.kc k.kd
      k.ab.symm k.ab k.ac k.bc k.bc k.dc.symm k.dc.symm
      (away xb hx) (left yc .refl) (unchanged ya k.ab k.ac) (unchanged za k.ab k.ac)
      (both zb zc).1 (both wb wc).1 (both zb zc).2 (away vc hv)
      (both wb wc).2 (both h.tb h.tc).2 (unchanged vd k.bd.symm k.dc) (unchanged h.ud k.bd.symm k.dc)
  · exact game4 s k ⟨(h.denied.swap k.kb k.kc v),
      (unchanged h.ta k.ab k.ac), (both h.tb h.tc).1, (unchanged h.td k.bd.symm k.dc), (both h.tb h.tc).2, (unchanged h.tf k.bf.symm k.cf.symm),
      (unchanged h.ua k.ab k.ac), (both h.ub h.uc).1, (unchanged h.ud k.bd.symm k.dc), (both h.ub h.uc).2, (unchanged h.uf k.bf.symm k.cf.symm)⟩
      (unchanged xa k.ab k.ac) (away xb hx) (unchanged xd k.bd.symm k.dc) (unchanged xf k.bf.symm k.cf.symm)
      (unchanged ya k.ab k.ac) (away yc hy)
      (unchanged za k.ab k.ac) (both zb zc).1 (both zb zc).2
      (both wb wc).1 (both wb wc).2
      (left vc .refl) (unchanged vd k.bd.symm k.dc)


theorem game6 (s : Sites x y z w v t u) (k : Palette K a b d c f)
    (h : EndState K P x y z w v t u a b d c f)
    (xa : P.miss x a) (xb : P.miss x b) (xd : P.miss x d) (xf : P.miss x f)
    (ya : P.miss y a) (yc : P.miss y c)
    (za : P.miss z a) (zb : P.miss z b) (zc : P.miss z c)
    (wa : P.miss w a) (wb : P.miss w b)
    (vd : P.miss v d) (vc : P.miss v c) : False := by
  rcases triple k.ac s.xw s.xv s.wv (.inl xa) (.inl wa) (.inr vc)
    with ⟨hw,hv⟩ | ⟨hx,hv⟩ | ⟨hx,hw⟩
  · exact (h.denied.swap k.ka k.kc x) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c a b c a d k.kc k.ka k.kb k.kc k.ka k.kd
      k.ac.symm k.ab k.ac k.bc k.ab.symm k.dc.symm k.ad
      (right xa .refl) (both ya yc).2 (both ya yc).1 (both za zc).1
      (unchanged zb k.ab.symm k.bc) (unchanged wb k.ab.symm k.bc) (both za zc).2 (away vc hv)
      (away wa hw) (both h.ta h.tc).1 (unchanged vd k.ad.symm k.dc) (unchanged h.ud k.ad.symm k.dc)
  · exact game5 s k ⟨(h.denied.swap k.ka k.kc w),
      (both h.ta h.tc).1, (unchanged h.tb k.ab.symm k.bc), (unchanged h.td k.ad.symm k.dc), (both h.ta h.tc).2, (unchanged h.tf k.af.symm k.cf.symm),
      (both h.ua h.uc).1, (unchanged h.ub k.ab.symm k.bc), (unchanged h.ud k.ad.symm k.dc), (both h.ua h.uc).2, (unchanged h.uf k.af.symm k.cf.symm)⟩
      (away xa hx) (unchanged xb k.ab.symm k.bc) (unchanged xd k.ad.symm k.dc) (unchanged xf k.af.symm k.cf.symm)
      (both ya yc).1 (both ya yc).2
      (both za zc).1 (unchanged zb k.ab.symm k.bc) (both za zc).2
      (unchanged wb k.ab.symm k.bc) (right wa .refl)
      (unchanged vd k.ad.symm k.dc) (away vc hv)
  · exact (h.denied.swap k.ka k.kc v) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      a c b a a d k.ka k.kc k.kb k.ka k.ka k.kd
      k.ac k.bc.symm k.ac.symm k.ab.symm k.ab.symm k.ad k.ad
      (away xa hx) (both ya yc).1 (both ya yc).2 (both za zc).2
      (unchanged zb k.ab.symm k.bc) (unchanged wb k.ab.symm k.bc) (both za zc).1 (left vc .refl)
      (away wa hw) (both h.ta h.tc).1 (unchanged vd k.ad.symm k.dc) (unchanged h.ud k.ad.symm k.dc)


theorem game7 (s : Sites x y z w v t u) (k : Palette K a b d c f)
    (h : EndState K P x y z w v t u a b d c f)
    (xa : P.miss x a) (xb : P.miss x b) (xd : P.miss x d) (xf : P.miss x f)
    (ya : P.miss y a) (yc : P.miss y c)
    (za : P.miss z a) (zb : P.miss z b) (zd : P.miss z d)
    (wa : P.miss w a) (wb : P.miss w b)
    (vd : P.miss v d) (vc : P.miss v c) : False := by
  rcases triple k.dc.symm s.xy s.xz s.yz (.inr xd) (.inl yc) (.inr zd)
    with ⟨hy,hz⟩ | ⟨hx,hz⟩ | ⟨hx,hy⟩
  · exact (h.denied.swap k.kc k.kd x) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c a b d a c k.kc k.ka k.kb k.kd k.ka k.kc
      k.ac.symm k.ab k.ad k.bd k.ab.symm k.dc k.ac
      (left xd .refl) (away yc hy) (unchanged ya k.ac k.ad) (unchanged za k.ac k.ad)
      (unchanged zb k.bc k.bd) (unchanged wb k.bc k.bd) (away zd hz) (both vc vd).2
      (unchanged wa k.ac k.ad) (unchanged h.ta k.ac k.ad) (both vc vd).1 (both h.uc h.ud).1
  · exact (h.denied.swap k.kc k.kd y) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      d a b d a c k.kd k.ka k.kb k.kd k.ka k.kc
      k.ad.symm k.ab k.ad k.bd k.ab.symm k.dc k.ac
      (away xd hx) (right yc .refl) (unchanged ya k.ac k.ad) (unchanged za k.ac k.ad)
      (unchanged zb k.bc k.bd) (unchanged wb k.bc k.bd) (away zd hz) (both vc vd).2
      (unchanged wa k.ac k.ad) (unchanged h.ta k.ac k.ad) (both vc vd).1 (both h.uc h.ud).1
  · exact game6 s k ⟨(h.denied.swap k.kc k.kd z),
      (unchanged h.ta k.ac k.ad), (unchanged h.tb k.bc k.bd), (both h.tc h.td).2, (both h.tc h.td).1, (unchanged h.tf k.cf.symm k.df.symm),
      (unchanged h.ua k.ac k.ad), (unchanged h.ub k.bc k.bd), (both h.uc h.ud).2, (both h.uc h.ud).1, (unchanged h.uf k.cf.symm k.df.symm)⟩
      (unchanged xa k.ac k.ad) (unchanged xb k.bc k.bd) (away xd hx) (unchanged xf k.cf.symm k.df.symm)
      (unchanged ya k.ac k.ad) (away yc hy)
      (unchanged za k.ac k.ad) (unchanged zb k.bc k.bd) (left zd .refl)
      (unchanged wa k.ac k.ad) (unchanged wb k.bc k.bd)
      (both vc vd).2 (both vc vd).1


theorem game8 (s : Sites x y z w v t u) (k : Palette K a b d c f)
    (h : EndState K P x y z w v t u a b d c f)
    (xa : P.miss x a) (xb : P.miss x b) (xd : P.miss x d) (xf : P.miss x f)
    (ya : P.miss y a) (yc : P.miss y c)
    (za : P.miss z a) (zb : P.miss z b) (zd : P.miss z d)
    (wa : P.miss w a) (wb : P.miss w b)
    (vd : P.miss v d) (vf : P.miss v f) : False := by
  rcases triple k.cf s.xy s.xv s.yv (.inr xf) (.inl yc) (.inr vf)
    with ⟨hy,hv⟩ | ⟨hx,hv⟩ | ⟨hx,hy⟩
  · exact (h.denied.swap k.kc k.kf x) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c a b d a f k.kc k.ka k.kb k.kd k.ka k.kf
      k.ac.symm k.ab k.ad k.bd k.ab.symm k.df k.af
      (left xf .refl) (away yc hy) (unchanged ya k.ac k.af) (unchanged za k.ac k.af)
      (unchanged zb k.bc k.bf) (unchanged wb k.bc k.bf) (unchanged zd k.dc k.df) (unchanged vd k.dc k.df)
      (unchanged wa k.ac k.af) (unchanged h.ta k.ac k.af) (away vf hv) (both h.uc h.uf).2
  · exact (h.denied.swap k.kc k.kf y) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      f a b d a f k.kf k.ka k.kb k.kd k.ka k.kf
      k.af.symm k.ab k.ad k.bd k.ab.symm k.df k.af
      (away xf hx) (right yc .refl) (unchanged ya k.ac k.af) (unchanged za k.ac k.af)
      (unchanged zb k.bc k.bf) (unchanged wb k.bc k.bf) (unchanged zd k.dc k.df) (unchanged vd k.dc k.df)
      (unchanged wa k.ac k.af) (unchanged h.ta k.ac k.af) (away vf hv) (both h.uc h.uf).2
  · exact game7 s k ⟨(h.denied.swap k.kc k.kf v),
      (unchanged h.ta k.ac k.af), (unchanged h.tb k.bc k.bf), (unchanged h.td k.dc k.df), (both h.tc h.tf).1, (both h.tc h.tf).2,
      (unchanged h.ua k.ac k.af), (unchanged h.ub k.bc k.bf), (unchanged h.ud k.dc k.df), (both h.uc h.uf).1, (both h.uc h.uf).2⟩
      (unchanged xa k.ac k.af) (unchanged xb k.bc k.bf) (unchanged xd k.dc k.df) (away xf hx)
      (unchanged ya k.ac k.af) (away yc hy)
      (unchanged za k.ac k.af) (unchanged zb k.bc k.bf) (unchanged zd k.dc k.df)
      (unchanged wa k.ac k.af) (unchanged wb k.bc k.bf)
      (unchanged vd k.dc k.df) (left vf .refl)


theorem game9 (s : Sites x y z w v t u) (k : Palette K a b d c f)
    (h : EndState K P x y z w v t u a b d c f)
    (xa : P.miss x a) (xb : P.miss x b) (xd : P.miss x d) (xf : P.miss x f)
    (ya : P.miss y a) (yc : P.miss y c)
    (za : P.miss z a) (zb : P.miss z b) (zd : P.miss z d)
    (wb : P.miss w b) (wc : P.miss w c)
    (vd : P.miss v d) (vf : P.miss v f) : False := by
  rcases triple k.ac s.xz s.xw s.zw (.inl xa) (.inl za) (.inr wc)
    with ⟨hz,hw⟩ | ⟨hx,hw⟩ | ⟨hx,hz⟩
  · exact (h.denied.swap k.ka k.kc x) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c a b d c f k.kc k.ka k.kb k.kd k.kc k.kf
      k.ac.symm k.ab k.ad k.bd k.bc k.df k.cf
      (right xa .refl) (both ya yc).2 (both ya yc).1 (away za hz)
      (unchanged zb k.ab.symm k.bc) (unchanged wb k.ab.symm k.bc) (unchanged zd k.ad.symm k.dc) (unchanged vd k.ad.symm k.dc)
      (away wc hw) (both h.ta h.tc).2 (unchanged vf k.af.symm k.cf.symm) (unchanged h.uf k.af.symm k.cf.symm)
  · exact (h.denied.swap k.ka k.kc z) _ (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      a c b d c f k.ka k.kc k.kb k.kd k.kc k.kf
      k.ac k.bc.symm k.dc.symm k.bd k.bc k.df k.cf
      (away xa hx) (both ya yc).1 (both ya yc).2 (right za .refl)
      (unchanged zb k.ab.symm k.bc) (unchanged wb k.ab.symm k.bc) (unchanged zd k.ad.symm k.dc) (unchanged vd k.ad.symm k.dc)
      (away wc hw) (both h.ta h.tc).2 (unchanged vf k.af.symm k.cf.symm) (unchanged h.uf k.af.symm k.cf.symm)
  · exact game8 s k ⟨(h.denied.swap k.ka k.kc w),
      (both h.ta h.tc).1, (unchanged h.tb k.ab.symm k.bc), (unchanged h.td k.ad.symm k.dc), (both h.ta h.tc).2, (unchanged h.tf k.af.symm k.cf.symm),
      (both h.ua h.uc).1, (unchanged h.ub k.ab.symm k.bc), (unchanged h.ud k.ad.symm k.dc), (both h.ua h.uc).2, (unchanged h.uf k.af.symm k.cf.symm)⟩
      (away xa hx) (unchanged xb k.ab.symm k.bc) (unchanged xd k.ad.symm k.dc) (unchanged xf k.af.symm k.cf.symm)
      (both ya yc).1 (both ya yc).2
      (away za hz) (unchanged zb k.ab.symm k.bc) (unchanged zd k.ad.symm k.dc)
      (left wc .refl) (unchanged wb k.ab.symm k.bc)
      (unchanged vd k.ad.symm k.dc) (unchanged vf k.af.symm k.cf.symm)

end V6.Arms
