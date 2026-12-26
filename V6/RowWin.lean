import V6.Row

/-! The explicit four-edge completion in (3.1), including preservation
of all colors outside the permitted palette. -/
namespace V6.Row
open Color

variable {V : Type} {D : ℕ} {K : Finset (Fin D)} {L : Sites V} {P Q : Color V D}
  {x y v w : V} {e a b c d m n o l i : Fin D}

theorem cut_left (h : P.edge x y a) : (P.cut x y).miss y a := by
  rintro ⟨z, f, g⟩
  exact g (.inr ⟨P.det f (P.symm h), rfl⟩)

theorem cut_preserve (h : P.miss v a) : (P.cut x y).miss v a := by
  rintro ⟨z, f, _⟩
  exact h ⟨_, f⟩

private theorem keep_cut (h : P.edge x y a) (ha : a ∈ K) : Keeps K P (P.cut x y) := by
  intro r s c hc
  refine ⟨fun g => g.1, fun g => ⟨g, ?_⟩⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact hc ((P.uniq h g) ▸ ha)
  · exact hc ((P.uniq (P.symm h) g) ▸ ha)

private theorem keep_fill (hne : x ≠ y) (hn : ¬ P.adj x y)
    (mx : P.miss x b) (my : P.miss y b) (hb : b ∈ K) :
    Keeps K P (fill hne hn mx my) := by
  intro r s c hc
  constructor
  · rintro (h | ⟨_, rfl⟩)
    · exact h
    · exact (hc hb).elim
  · exact Or.inl

def Same (K : Finset (Fin D)) (P Q : Color V D) :=
  (∀ r s, Q.adj r s ↔ P.adj r s) ∧ Keeps K P Q

theorem restore (h : P.edge x y a) (ha : a ∈ K) (hb : b ∈ K)
    (g : Same K (P.cut x y) Q) (mx : Q.miss x b) (my : Q.miss y b) :
    ∃ R : Color V D, Same K P R ∧
      ∀ {v c}, Q.miss v c → (c ≠ b ∨ (v ≠ x ∧ v ≠ y)) → R.miss v c := by
  have hn : ¬ Q.adj x y := fun e =>
    (cut_adj.mp ((g.1 x y).mp e)).2 (.inl ⟨rfl, rfl⟩)
  have ne := adj_ne (P := P) (u := x) (v := y) ⟨_, h⟩
  refine ⟨fill ne hn mx my, ⟨?_, ?_⟩, ?_⟩
  · intro r s
    rw [fill_adj, aug, g.1, cut_adj]
    constructor
    · rintro (⟨hr, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hr
      · exact ⟨_, h⟩
      · exact ⟨_, P.symm h⟩
    · intro e
      by_cases hs : r = x ∧ s = y ∨ s = x ∧ r = y
      · exact .inr hs
      · exact .inl ⟨e, hs⟩
  · intro r s c hc
    exact (keep_fill ne hn mx my hb r s c hc).trans
      ((g.2 r s c hc).trans (keep_cut h ha r s c hc))
  · rintro v c f hc ⟨z, h' | ⟨d, eq⟩⟩
    · exact f ⟨_,h'⟩
    · have hv := hc.resolve_left (fun h' => h' eq)
      exact d.elim (fun t => hv.1 t.1) (fun t => hv.2 t.2)

theorem close (g : Same K P Q) (hne : x ≠ y) (hn : ¬P.adj x y)
    (mx : Q.miss x a) (my : Q.miss y a) (ha : a ∈ K) : Completes K P x y := by
  have hn' : ¬Q.adj x y := fun e => hn ((g.1 x y).mp e)
  refine ⟨fill hne hn' mx my, ?_, ?_⟩
  · intro r s
    rw [fill_adj, aug, g.1, aug]
  · intro r s c hc
    exact (keep_fill hne hn' mx my ha r s c hc).trans (g.2 r s c hc)

/-- Erase yz, zw, wt, wu and give them colors b, a, b, i, where i is d
in the first case of (3.1) and c in the second. Then xy takes a. -/
private theorem realize (h : State K L P e a b c d m n o l)
    (ab : a ≠ b) (my : P.miss L.y b) (mt : P.miss L.t b)
    (hi : i ∈ K) (ia : i ≠ a) (ib : i ≠ b)
    (hc : a = c ∨ a = d) (hi' : i = d ∨ i = c)
    (mu : i = d ∨ P.miss L.u i) (mx : P.miss L.x a) :
    Completes K P L.x L.y := by
  let R := P.cut L.y L.z
  let S := R.cut L.z L.w
  let T := S.cut L.w L.t
  let U := T.cut L.w L.u
  have eb : R.edge L.z L.w b :=
    ⟨h.eb, fun f => f.elim (fun g => L.yz g.1.symm) (fun g => L.yw g.1.symm)⟩
  have ec : S.edge L.w L.t c :=
    ⟨⟨h.ec, fun f => f.elim (fun g => L.yw g.1.symm) (fun g => L.yt g.1.symm)⟩,
      fun f => f.elim (fun g => L.zw g.1.symm) (fun g => L.zt g.1.symm)⟩
  have ed : T.edge L.w L.u d :=
    ⟨⟨⟨h.ed, fun f => f.elim (fun g => L.yw g.1.symm) (fun g => L.yu g.1.symm)⟩,
      fun f => f.elim (fun g => L.zw g.1.symm) (fun g => L.zu g.1.symm)⟩,
      fun f => f.elim (fun g => L.tu g.2.symm) (fun g => L.wu g.1.symm)⟩
  have wc : U.miss L.w c := cut_preserve (cut_miss ec)
  have wd : U.miss L.w d := cut_miss ed
  have wi : U.miss L.w i := hi'.elim (fun q => q.symm ▸ wd) (fun q => q.symm ▸ wc)
  have wa : U.miss L.w a := hc.elim (fun q => q.symm ▸ wc) (fun q => q.symm ▸ wd)
  have wb : U.miss L.w b := cut_preserve (cut_preserve (cut_left eb))
  have ui : U.miss L.u i := by
    rcases mu with rfl | u
    · exact cut_left ed
    · exact cut_preserve (cut_preserve (cut_preserve (cut_preserve u)))
  have tb : U.miss L.t b := cut_preserve (cut_preserve (cut_preserve (cut_preserve mt)))
  have zb : U.miss L.z b := cut_preserve (cut_preserve (cut_miss eb))
  have za : U.miss L.z a := cut_preserve (cut_preserve (cut_preserve (cut_left h.ea)))
  have ya : U.miss L.y a := cut_preserve (cut_preserve (cut_preserve (cut_miss h.ea)))
  have yb : U.miss L.y b := cut_preserve (cut_preserve (cut_preserve (cut_preserve my)))
  have xa : U.miss L.x a := cut_preserve (cut_preserve (cut_preserve (cut_preserve mx)))
  have g : Same K U U := ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨A, ga, ra⟩ := restore ed h.kd hi g wi ui
  obtain ⟨B, gb, rb⟩ := restore ec h.kc h.kb ga
    (ra wb (.inl ib.symm)) (ra tb (.inl ib.symm))
  obtain ⟨C, gc, rc⟩ := restore eb h.kb h.ka gb
    (rb (ra za (.inl ia.symm)) (.inl ab))
    (rb (ra wa (.inl ia.symm)) (.inl ab))
  obtain ⟨F, gf, rf⟩ := restore h.ea h.ka h.kb gc
    (rc (rb (ra yb (.inl ib.symm)) (.inr ⟨L.yw,L.yt⟩)) (.inl ab.symm))
    (rc (rb (ra zb (.inl ib.symm)) (.inr ⟨L.zw,L.zt⟩)) (.inl ab.symm))
  exact close gf L.xy h.blank
    (rf (rc (rb (ra xa (.inl ia.symm)) (.inl ab)) (.inr ⟨L.xz,L.xw⟩)) (.inl ab))
    (rf (rc (rb (ra ya (.inl ia.symm)) (.inl ab)) (.inr ⟨L.yz,L.yw⟩)) (.inl ab)) h.ka

theorem State.win [Fintype V] (h : State K L P e a b c d m n o l)
    (hb : e = b) (ht : b = m ∨ b = n)
    (ha : a = c ∨ (a = d ∧ (c = o ∨ c = l))) : False := by
  have my : P.miss L.y b := hb ▸ h.my
  have mt : P.miss L.t b := ht.elim (fun q => q.symm ▸ h.mt) (fun q => q.symm ▸ h.nt)
  have ab : a ≠ b := fun z => my ⟨_, z ▸ h.ea⟩
  have mx := h.only a h.ka (fun s => ab (s.trans hb))
  have db : d ≠ b := fun z => L.zu (P.det (P.symm h.eb) (z ▸ h.ed))
  have cb : c ≠ b := fun z => L.zt (P.det (P.symm h.eb) (z ▸ h.ec))
  have cd : c ≠ d := fun z => L.tu (P.det h.ec (z.symm ▸ h.ed))
  apply h.blocked
  rcases ha with ac | ⟨ad, hu⟩
  · exact realize h ab my mt h.kd (fun z => cd (ac.symm.trans z.symm)) db
      (.inl ac) (.inl rfl) (.inl rfl) mx
  · have mu : P.miss L.u c := hu.elim (fun q => q.symm ▸ h.ou) (fun q => q.symm ▸ h.lu)
    exact realize h ab my mt h.kc (fun z => cd (z.trans ad)) cb
      (.inr ad) (.inr rfl) (.inr mu) mx

end V6.Row

