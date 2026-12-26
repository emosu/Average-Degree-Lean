import V6.JointRegular
import V6.Partition
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}

def candidates (P : Color V D) (x y : V) (e : Fin D) (fixed : Bool)
    (I : Finset (Fin D)) (j : ℕ) :=
  P.destSet x y (P.failures x y e fixed (P.missing x) I j)

def kept (P : Color V D) (x y : V) (e : Fin D) (fixed : Bool)
    (I : Finset (Fin D)) (j : ℕ) :=
  (candidates P x y e fixed I j).filter fun v => fixed = true →
    ∀ a u, P.edge x v a → P.edge y u a → ∀ i ∈ P.missing x, P.sees u i

def Tp (G : Graph V) (D : ℕ) (v : V) :=
  (∑ t ∈ G.N v, (G.p D t:ℝ))/(D:ℝ)

def primed (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (j : ℕ) :=
  (kept P x y e fixed I j).filter fun v => fixed = true →
    (G.p D v:ℝ) ≤ Real.log D ∧ Tp G D v ≤ Real.log D

structure Allowed (P : Color V D) (x y v : V) (fixed : Bool) (I : Finset (Fin D))
    (j : ℕ) (K : Finset (Fin D)) : Prop where
  reserve : Disjoint K (P.missing x \ I)
  out : (K \ P.missing x).card ≤ 11 + 2*j
  ins : fixed = false → (K ∩ P.missing x).card ≤ 8+j
  move : P.Moves x y v Kᶜ

def regular (P : Color V D) (x y v : V) (fixed : Bool) (I : Finset (Fin D))
    (j : ℕ) (c : Fin D) : Prop :=
  ∃ K, Allowed P x y v fixed I j K ∧ c ∉ K

theorem candidate_iff :
    v ∈ candidates P x y e fixed I j ↔
    ∃ a, P.edge x v a ∧ (P.miss y a ∨
      ∃ u, P.edge y u a ∧ P.success x y u a e fixed (P.missing x) I j) := by
  constructor
  · intro hv
    obtain ⟨a,ev,n⟩ := (mem_filter.mp hv).2
    refine ⟨a,ev,?_⟩
    by_cases my : P.miss y a
    · exact .inl my
    obtain ⟨u,eu⟩ := not_not.mp my
    refine .inr ⟨u,eu,?_⟩
    by_contra ns
    exact n u (mem_filter.mpr ⟨mem_univ _,a,eu,ns,.inr
      (fun m => mem_missing.mp m ⟨_,ev⟩)⟩) eu
  · rintro ⟨a,ev,h⟩
    refine mem_filter.mpr ⟨mem_univ _,a,ev,?_⟩
    intro z hz ez
    rcases h with my|⟨u,eu,s⟩
    · exact my ⟨_,ez⟩
    cases P.det ez eu
    obtain ⟨b,eb,ns,_⟩ := (mem_filter.mp hz).2
    cases P.uniq eb ez
    exact ns s

theorem is_direct (b : P.Blank x y) (ev : P.edge x v a) (my : P.miss y a)
    (fixed : Bool) (I : Finset (Fin D)) (j : ℕ) :
    Allowed P x y v fixed I j {a} := by
  refine ⟨disjoint_singleton_left.mpr fun m =>
    mem_missing.mp (mem_sdiff.mp m).1 ⟨_,ev⟩,?_,?_,DCount.direct b ev my⟩
  · have h := card_le_card (show ({a} : Finset (Fin D)) \ P.missing x ⊆ {a} from sdiff_subset)
    rw [card_singleton] at h
    omega
  · intro _
    have h := card_le_card (show ({a} : Finset (Fin D)) ∩ P.missing x ⊆ {a} from inter_subset_left)
    rw [card_singleton] at h
    omega

omit [Fintype V] in
theorem of_level {F : Finset (Fin D)} (ev : P.edge x v a)
    (mv : P.levelMove x y a e fixed (P.missing x) I j F) :
    ∃ K, Allowed P x y v fixed I j K ∧ Disjoint K F := by
  obtain ⟨w,ew,K,_,_,ds,ho,hi,move⟩ := mv
  cases P.det ev ew
  rw [disjoint_union_right] at ds
  exact ⟨K,⟨ds.1,ho,hi,move⟩,ds.2⟩

theorem candidate_move (b : P.Blank x y) (hv : v ∈ candidates P x y e fixed I j) :
    ∃ K, Allowed P x y v fixed I j K := by
  obtain ⟨a,ev,ma|⟨u,eu,s⟩⟩ := candidate_iff.mp hv
  · exact ⟨_,is_direct b ev ma _ _ _⟩
  obtain ⟨K,k,_⟩ := of_level ev s.1
  exact ⟨K,k⟩

theorem nonregular_fixed (b : P.Blank x y) (hv : v ∈ candidates P x y e fixed I j)
    (ev : P.edge x v a) (na : c ≠ a) (ne : c ≠ e)
    (no : ¬ regular P x y v fixed I j c) :
    fixed = true ∧ ∃ u, P.edge y u a ∧ (c ∈ P.missing x ∨
      P.miss u c ∧ ∃ i ∈ I, P.record x i c ≠ some u) := by
  obtain ⟨g,eg,h⟩ := candidate_iff.mp hv
  cases P.uniq ev eg
  rcases h with my|⟨u,eu,s⟩
  · exact (no ⟨_,is_direct b ev my _ _ _,by simpa⟩).elim
  have fail : ¬ (fixed = true → c ∉ P.missing x ∧ (P.sees u c ∨
      (P.miss u c ∧ ∀ i ∈ I, P.record x i c = some u))) := by
    intro ok
    obtain ⟨K,ka,d⟩ := of_level ev (s.2 c ⟨na,ne,ok⟩)
    exact no ⟨K,ka,disjoint_singleton_right.mp d⟩
  push_neg at fail
  obtain ⟨f,fail⟩ := fail
  refine ⟨f,u,eu,?_⟩
  by_cases mc : c ∈ P.missing x
  · exact .inl mc
  obtain ⟨nm,h⟩ := fail mc
  exact .inr ⟨nm,h nm⟩

end
end V6.Joint
