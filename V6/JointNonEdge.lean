import V6.JointNonBase

/-! The auxiliary sweeps may be performed before the nonregular sweep,
because they preserve the entire subgraph on i and g, and both a edges. -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} {D : ℕ} {P Q B : Color V D} {x y z u v w t : V}
  {R I H : Finset (Fin D)} {a g c d i j b : Fin D}

/-- The recoloring can be a sequence of any length. Only its palette
and its effect on the terminal are needed. -/
def Reassign (P : Color V D) (x t : V) (R : Finset (Fin D)) (a g : Fin D) : Prop :=
  ∃ j ∈ R ∩ P.missing x, ∃ B : Color V D,
    Row.Off P B x (insert a (insert g (P.missing x \ R)))ᶜ ∧ B.miss t j

theorem reassign_of_off (hj : j ∈ R ∩ P.missing x) (mv : Row.Off P B x H)
    (used : ∀ c ∈ H, c ≠ a ∧ c ≠ g ∧ (c = j ∨ c ∉ P.missing x)) (m : B.miss t j) :
    Reassign P x t R a g := by
  refine ⟨j,hj,B,⟨mv.adj,?_,mv.star⟩,m⟩
  intro r s c hc
  apply mv.keep
  intro u
  obtain ⟨ca,cg,other⟩ := used c u
  apply hc
  rw [mem_compl,mem_insert,mem_insert]
  refine not_or.mpr ⟨ca,not_or.mpr ⟨cg,?_⟩⟩
  intro ci
  obtain ⟨cx,nr⟩ := mem_sdiff.mp ci
  exact other.elim (fun eq => nr (eq.symm ▸ (mem_inter.mp hj).1)) (fun n => n cx)

theorem auxiliary_sweeps (hj : j ∈ R ∩ P.missing x)
    (used : ∀ c ∈ H, c ≠ a ∧ c ≠ g ∧ (c = j ∨ c ∉ P.missing x))
    (path : Relation.ReflTransGen (fun S T : Color V D =>
      ∃ p ∈ H, ∃ q ∈ H, T = S.sweep x p q) P B) (m : B.miss t j) :
    Reassign P x t R a g := by
  suffices mv : Row.Off P B x H from reassign_of_off hj mv used m
  clear m
  induction path with
  | refl => exact ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  | tail _ next ih =>
    obtain ⟨p,hp,q,hq,rfl⟩ := next
    simpa only [union_idempotent] using ih.join (Row.Off.sweep _ x hp hq)

variable [Fintype V]

theorem Nonregular.keep_edge (s : Nonregular P x y u v R a g i) (h : P.Blank x y)
    (hd : P.deg x y y ≤ D) (vt : P.edge v t g) (can : Reassign P x t R a g) :
    (P.sweep x i g).edge v t g := by
  obtain ⟨j,hj,B,mv,mj⟩ := can
  let K := insert a (insert g (P.missing x \ R))
  have fixed : Agree K P B := fun r t c hc =>
    (mv.keep _ _ _ (fun m => mem_compl.mp m hc)).symm
  have ia : i ∈ P.missing x := (mem_sdiff.mp s.free).1
  have ji : j ≠ i := fun eq => (mem_sdiff.mp s.free).2 (eq ▸ (mem_inter.mp hj).1)
  have jg : j ≠ g := fun eq => s.outside (eq ▸ (mem_inter.mp hj).2)
  have ak : a ∈ K := mem_insert_self _ _
  have gk : g ∈ K := by simp [K]
  have ik : i ∈ K := mem_insert_of_mem (mem_insert_of_mem s.free)
  have star (c : Fin D) : B.miss x c ↔ P.miss x c :=
    not_congr (exists_congr fun _ => mv.star _ _)
  have ux : ¬ B.link i g x u := fun l => s.path h (fixed.symm.link ik gk l)
  have iu := (off_path ux).2.mpr ((fixed.miss gk).mp s.absent)
  have ya := (sweep_fixed (i := i) (j := g) (x := x) s.ia.symm s.ga.symm).mpr
    ((fixed _ _ _ ak).mp s.yu)
  have xa := (sweep_fixed (i := i) (j := g) (x := x) s.ia.symm s.ga.symm).mpr
    ((fixed _ _ _ ak).mp s.xv)
  have adj : ∀ r t, (B.sweep x i g).adj r t ↔ P.adj r t :=
    fun _ _ => sweep_adj.trans (mv.adj _ _)
  have no := (destination (h.transfer adj) (by rw [switched_degree adj]; exact hd)
    ya xa (sweep_at_x.mpr ((star i).mpr (mem_missing.mp ia)))
    (sweep_at_x.mpr ((star j).mpr (mem_missing.mp (mem_inter.mp hj).2))) ji.symm iu).2
  have ln : P.link i g x v := by
    by_contra nl
    have bv : ¬ B.link i g x v := fun bl => nl (fixed.symm.link ik gk bl)
    apply no t
    · rw [sweep_edge,if_pos bv,Equiv.swap_apply_left]
      exact (fixed _ _ _ gk).mp vt
    · rwa [sweep_miss,Equiv.swap_apply_of_ne_of_ne ji jg,ite_self]
  rwa [sweep_edge,if_neg (not_not.mpr ln)]

theorem Nonregular.inverse_edge (s : Nonregular P x y u v R a g i)
    (s' : Nonregular Q x y u w R b c j) (h : P.Blank x y) (h' : Q.Blank x y)
    (hd : P.deg x y y ≤ D) (hd' : Q.deg x y y ≤ D)
    (vt : P.edge v t g) (wt : Q.edge w t c)
    (can : Reassign P x t R a g) (can' : Reassign Q x t R b c)
    (same : P.sweep x i g = Q.sweep x j c) : g = c ∧ P = Q := by
  have vw := (s.recover s' h h' same).2.2
  have e := s.keep_edge h hd vt can
  rw [same,vw] at e
  have gc := (Q.sweep x j c).uniq e (s'.keep_edge h' hd' wt can')
  subst c
  exact ⟨rfl,s.inverse s' h h' same⟩

end
end V6.Joint