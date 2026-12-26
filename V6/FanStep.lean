import V6.FanBounds

/-! Moving a blank through a vertex with a light neighbor. -/
namespace V6.Graph.Chain
open Color Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y w v t k z : V} {e b i c a : Fin D}

structure Frame (G : Graph V) (P : Color V D) (x y : V) : Prop where
  B : P.Blank x y
  E : ∀ r s, P.aug x y r s ↔ G.adj r s

theorem Frame.deg (f : Frame G P x y) (v : V) : P.deg x y v = G.deg v := by
  unfold Color.deg Graph.deg N
  rw [show P.aug x y v = G.adj v by exact funext fun w => propext (f.E v w)]

omit [Fintype V] in
theorem Frame.transfer (f : Frame G P x y) (h : ∀ r s, Q.adj r s ↔ P.adj r s) :
    Frame G Q x y :=
  ⟨f.B.transfer h, fun r s => by rw [← f.E, aug, aug, h]⟩

omit [Fintype V] in
theorem Frame.edge (f : Frame G P x y) (h : P.edge v w c) : G.adj v w :=
  (f.E _ _).mp (.inl ⟨_, h⟩)

omit [Fintype V] in
theorem Frame.blank (f : Frame G P x y) : G.adj x y :=
  (f.E _ _).mp (.inr (.inl ⟨rfl,rfl⟩))

def Fixed (P Q : Color V D) (i : Fin D) : Prop :=
  ∀ r s, Q.edge r s i ↔ P.edge r s i

omit [Fintype V] in
theorem Fixed.miss (h : Fixed P Q i) : Q.miss v i ↔ P.miss v i := by
  simp only [Color.miss, sees, h _ _]

omit [Fintype V] in
theorem Fixed.trans {R : Color V D} (h : Fixed P Q i) (g : Fixed Q R i) : Fixed P R i :=
  fun r s => (g r s).trans (h r s)

omit [Fintype V] in
private theorem fixedCut (h : P.edge x y c) (hi : i ≠ c) : Fixed P (P.cut x y) i := by
  intro r s
  refine ⟨fun e => e.1, fun e => ⟨e, ?_⟩⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact hi (P.uniq e h)
  · exact hi (P.uniq e (P.symm h))

omit [Fintype V] in
private theorem fixedFill (hne : x ≠ y) (hn : ¬P.adj x y)
    (mx : P.miss x c) (my : P.miss y c) (hi : i ≠ c) :
    Fixed P (fill hne hn mx my) i := by
  intro r s
  exact ⟨fun e => e.elim id (fun h => (hi h.2).elim), Or.inl⟩

/-- A reason for leaving a vertex uncovered, with a designated witness z.
For a genuinely missing color take z=x. -/
structure Test (G : Graph V) (P : Color V D) (x k : V) (b : Fin D) (z : V) : Prop where
  low : G.deg z ≤ 10
  event : (P.miss k b ∧ z = x) ∨ (P.edge k z b ∧ z ≠ x)

theorem Test.no (h : Test G P x k b z) (e : P.edge x k b) : False := by
  rcases h.event with ⟨m,_⟩ | ⟨u,n⟩
  · exact m ⟨_, P.symm e⟩
  · exact n (P.det u (P.symm e))

theorem Test.same (h : Test G P x k b z) (g : Fixed P Q b) : Test G Q x k b z := by
  refine ⟨h.low, ?_⟩
  rw [g.miss, g]
  exact h.event

/-- Fill xy using xw after optionally changing yt to a fresh color i. -/
theorem slide (f : Frame G P x y) (ew : P.edge x w c)
    (r : Test G P x y c t) (ms : P.edge y t c → P.miss y i ∧ P.miss t i)
    (ic : i ≠ c) (h : Test G P x k b z) (kx : k ≠ x) (ky : k ≠ y)
    (ib : i ≠ b) (zy : z ≠ y) :
    ∃ Q, Frame G Q x w ∧ Q.miss w c ∧
      (∀ j, j ≠ c → j ≠ i → Fixed P Q j) ∧ Test G Q x k b z := by
  have mn : ∃ R : Color V D, Frame G R x y ∧ R.miss y c ∧ R.edge x w c ∧
      (∀ j, j ≠ c → j ≠ i → Fixed P R j) ∧ Test G R x k b z := by
    rcases r.event with ⟨m, _⟩ | ⟨et, tx⟩
    · exact ⟨P,f,m,ew,fun _ _ _ _ _ => Iff.rfl,h⟩
    obtain ⟨mi,mt⟩ := ms et
    have yt := adj_ne (P := P) (u := y) (v := t) ⟨_,et⟩
    have n : ¬ (P.cut y t).adj y t := fun e => (cut_adj.mp e).2 (.inl ⟨rfl,rfl⟩)
    have my' : (P.cut y t).miss y i := (fixedCut et ic).miss.mpr mi
    have mt' : (P.cut y t).miss t i := (fixedCut et ic).miss.mpr mt
    let R := fill yt n my' mt'
    have fixI : ∀ j, j ≠ i → Fixed (P.cut y t) R j :=
      fun _ hi => fixedFill yt n my' mt' hi
    refine ⟨R,f.transfer ?_, (fixI c ic.symm).miss.mpr (cut_miss et),
      (fixI c ic.symm x w).mpr ⟨ew, ?_⟩,
      fun j jc ji => (fixedCut et jc).trans (fixI _ ji), ?_⟩
    · intro u v
      unfold R
      rw [fill_adj, aug, cut_adj]
      constructor
      · rintro (⟨a,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact a
        · exact ⟨_, et⟩
        · exact ⟨_, P.symm et⟩
      · intro a
        by_cases g : u = y ∧ v = t ∨ v = y ∧ u = t
        · exact .inr g
        · exact .inl ⟨a,g⟩
    · exact fun g => g.elim (fun a => f.B.ne a.1) (fun a => tx a.2.symm)
    · apply Test.same _ (fixI _ ib.symm)
      refine ⟨h.low, ?_⟩
      rcases h.event with ⟨m, hx⟩ | ⟨e, hx⟩
      · exact .inl ⟨fun ⟨_,a,_⟩ => m ⟨_,a⟩,hx⟩
      · exact .inr ⟨⟨e,fun g => g.elim (fun a => ky a.1) (fun a => zy a.1)⟩,hx⟩
  obtain ⟨R,g,mc,e,fixR,hh⟩ := mn
  have n : ¬ (R.cut x w).adj x y := fun h => g.B.empty (cut_adj.mp h).1
  have my : (R.cut x w).miss y c := fun ⟨_,h,_⟩ => mc ⟨_,h⟩
  let Q := fill g.B.ne n (cut_miss e) my
  have s (u v) : Q.adj u v ↔ (R.adj u v ∧ ¬(u = x ∧ v = w ∨ v = x ∧ u = w)) ∨
      u = x ∧ v = y ∨ v = x ∧ u = y := by
    unfold Q
    rw [fill_adj, aug, cut_adj]
  have xw := adj_ne (P := R) (u := x) (v := w) ⟨_,e⟩
  have yw : y ≠ w := fun a => g.B.empty ⟨_,a.symm ▸ e⟩
  have a (u v) : Q.aug x w u v ↔ R.aug x y u v := by
    rw [aug, s, aug]
    constructor
    · rintro ((⟨a,_⟩ | a) | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact .inl a
      · exact .inr a
      · exact .inl ⟨_,e⟩
      · exact .inl ⟨_,R.symm e⟩
    · rintro (a | a)
      · by_cases d : u = x ∧ v = w ∨ v = x ∧ u = w
        · exact .inr d
        · exact .inl (.inl ⟨a,d⟩)
      · exact .inl (.inr a)
  refine ⟨Q, ⟨⟨xw,?_,?_⟩, fun u v => (a u v).trans (g.E u v)⟩, ?_, ?_, ?_⟩
  · rw [s]
    rintro (⟨_,g'⟩ | ⟨_,a'⟩ | ⟨a',_⟩)
    · exact g' (.inl ⟨rfl,rfl⟩)
    · exact yw a'.symm
    · exact xw a'.symm
  · exact fun S hS => g.B.block S (fun u v => (hS u v).trans (a u v))
  · rintro ⟨u, ⟨d,t'⟩ | ⟨z',_⟩⟩
    · exact t' (.inr ⟨R.det d (R.symm e),rfl⟩)
    · exact z'.elim (fun h' => xw h'.1.symm) (fun h' => yw h'.2.symm)
  · intro j jc ji
    exact (fixR j jc ji).trans ((fixedCut e jc).trans (fixedFill _ n (cut_miss e) my jc))
  · refine ⟨hh.low,?_⟩
    rcases hh.event with ⟨m,hx⟩ | ⟨et,hx⟩
    · left
      refine ⟨?_,hx⟩
      rintro ⟨u, ⟨d,_⟩ | ⟨z',_⟩⟩
      · exact m ⟨_,d⟩
      · exact z'.elim (fun h' => kx h'.1) (fun h' => ky h'.2)
    · exact .inr ⟨.inl ⟨et, fun d => d.elim (fun h' => kx h'.1) (fun h' => hx h'.1)⟩, hx⟩

end
end V6.Graph.Chain

