import V6.Destination
import V6.LossGraph
import V6.Splice
import V6.Opening

/-! Section 7. The sweep on a nonregular incidence. R is the reserved
set and the free inside set is the complement of R inside M(x). -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} {D : ℕ} {P Q B : Color V D} {x y z u v w t : V}
  {R I H : Finset (Fin D)} {a g c d i j b : Fin D}

structure Nonregular (P : Color V D) (x y u v : V) (R : Finset (Fin D))
    (a g i : Fin D) : Prop where
  xv : P.edge x v a
  yu : P.edge y u a
  full : ∀ c ∈ P.missing x, P.sees u c
  absent : P.miss u g
  outside : g ∉ P.missing x
  free : i ∈ P.missing x \ R
  off : P.record x i g ≠ some u

theorem Nonregular.ia (s : Nonregular P x y u v R a g i) : i ≠ a := by
  rintro rfl
  exact mem_missing.mp (mem_sdiff.mp s.free).1 ⟨v,s.xv⟩

theorem Nonregular.ga (s : Nonregular P x y u v R a g i) : g ≠ a := by
  rintro rfl
  exact s.absent ⟨y,P.symm s.yu⟩

theorem Nonregular.edges (s : Nonregular P x y u v R a g i) :
    (P.sweep x i g).edge y u a ∧ (P.sweep x i g).edge x v a :=
  ⟨(sweep_fixed s.ia.symm s.ga.symm).mpr s.yu,
   (sweep_fixed s.ia.symm s.ga.symm).mpr s.xv⟩

theorem star_sweep (P : Color V D) (x : V) (i g : Fin D) :
    (P.sweep x i g).missing x = P.missing x := by
  ext c
  simp only [mem_missing,sweep_at_x]

theorem switched_degree [Fintype V] (e : ∀ r s, Q.adj r s ↔ P.adj r s) (x y t : V) :
    Q.deg x y t = P.deg x y t := by
  have q : Q.aug x y t = P.aug x y t := by
    funext w
    simp only [aug,e]
  rw [deg,deg,q]

variable [Fintype V]

theorem Nonregular.path (s : Nonregular P x y u v R a g i) (h : P.Blank x y) :
    ¬ P.link i g x u := by
  have ux : u ≠ x := by
    rintro rfl
    exact h.empty ⟨a,P.symm s.yu⟩
  exact fun l => s.off (record_of (mem_missing.mp (mem_sdiff.mp s.free).1)
    (mt mem_missing.mpr s.outside) ux l s.absent)

theorem Nonregular.missing (s : Nonregular P x y u v R a g i) (h : P.Blank x y) :
    (P.sweep x i g).miss u i := (off_path (s.path h)).2.mpr s.absent

/-- In the swept image i is recovered at u, even if u has many outside
absences. The conclusion also holds for all of M(x), before deleting R. -/
theorem Nonregular.inside_unique (s : Nonregular P x y u v R a g i) (h : P.Blank x y) :
    (P.sweep x i g).missing u ∩ (P.sweep x i g).missing x = {i} := by
  rw [star_sweep]
  apply Subset.antisymm
  · intro c hc
    obtain ⟨m,cx⟩ := mem_inter.mp hc
    apply mem_singleton.mpr
    by_contra ci
    have cg : c ≠ g := by rintro rfl; exact s.outside cx
    obtain ⟨v,ev⟩ := s.full c cx
    exact mem_missing.mp m ⟨v,(sweep_fixed ci cg).mpr ev⟩
  · exact singleton_subset_iff.mpr (mem_inter.mpr
      ⟨mem_missing.mpr (s.missing h),(mem_sdiff.mp s.free).1⟩)

theorem Nonregular.seen (s : Nonregular P x y u v R a g i) (h : P.Blank x y)
    (hd : P.deg x y y ≤ D) (hk : 2 ≤ (P.missing x).card) :
    (P.sweep x i g).sees v i := by
  have ip := (mem_sdiff.mp s.free).1
  have pos : 0 < ((P.missing x).erase i).card := by rw [card_erase_of_mem ip]; omega
  obtain ⟨j,hj⟩ := card_pos.mp pos
  obtain ⟨ji,jx⟩ := mem_erase.mp hj
  have eq : ∀ r t, (P.sweep x i g).adj r t ↔ P.adj r t := fun _ _ => sweep_adj
  exact (destination (h.transfer eq) (by rw [switched_degree eq]; exact hd)
    s.edges.1 s.edges.2 (sweep_at_x.mpr (mem_missing.mp ip))
    (sweep_at_x.mpr (mem_missing.mp jx)) ji.symm (s.missing h)).1

theorem Nonregular.keep_absence (s : Nonregular P x y u v R a g i) (h : P.Blank x y)
    (hd : P.deg x y y ≤ D) (hk : 2 ≤ (P.missing x).card) (mg : P.miss v g) :
    (P.sweep x i g).miss v g := by
  by_cases l : P.link i g x v
  · rwa [sweep_miss,if_neg (not_not.mpr l)]
  exact ((off_path l).2.mpr mg (s.seen h hd hk)).elim

theorem Nonregular.recover (s : Nonregular P x y u v R a g i)
    (s' : Nonregular Q x y u w R b c j) (h : P.Blank x y) (h' : Q.Blank x y)
    (same : P.sweep x i g = Q.sweep x j c) :
    i = j ∧ a = b ∧ v = w := by
  have u₁ := s.inside_unique h
  have ⟨yu,xv⟩ := s.edges
  rw [same,s'.inside_unique h'] at u₁
  rw [same] at yu xv
  have ab := Q.sweep x j c |>.uniq yu s'.edges.1
  rw [ab] at xv
  exact ⟨(singleton_inj.mp u₁).symm,ab,(Q.sweep x j c).det xv s'.edges.2⟩

theorem Nonregular.inverse (s : Nonregular P x y u v R a g i)
    (s' : Nonregular Q x y u w R b g j) (h : P.Blank x y) (h' : Q.Blank x y)
    (same : P.sweep x i g = Q.sweep x j g) : P = Q := by
  have ij := (s.recover s' h h' same).1
  subst j
  exact sweep_twice.symm.trans ((congrArg (fun T : Color V D => T.sweep x i g) same).trans
    sweep_twice)

end
end V6.Joint