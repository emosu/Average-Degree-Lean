import V6.JointFourAll
import V6.JointLayer

/-! Instantiate the one-color count at primed destinations with the
actual filtered absence lists of the current layer. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
    {x y t v : V} {e c δ : Fin D} {I R C K : Finset (Fin D)}
    {H : V → Fin D → Finset (Fin D)} {p q : V × V} {fixed : Bool} {j n b r l M : ℕ}

def edgeList (P : Color V D) (x : V) (e : Fin D) (R : Finset (Fin D))
    (fixed : Bool) (H : V → Fin D → Finset (Fin D)) (C : Finset (Fin D))
    (c : Fin D) (p : V × V) := counts P x p.2 e R fixed (H p.1 c) C

def colored (G : Graph V) (P : Color V D) (x y : V) (e : Fin D) (fixed : Bool)
    (I : Finset (Fin D)) (l : ℕ) (R : Finset (Fin D))
    (H : V → Fin D → Finset (Fin D)) (C : Finset (Fin D)) (c : Fin D) :=
  univ.filter fun p : V × V => p.1 ∈ primed G P x y e fixed I l ∧ p.2 ≠ x ∧
    P.edge p.1 p.2 c ∧ Allowed P x y p.1 fixed I l (H p.1 c) ∧ c ∉ H p.1 c ∧
      (edgeList P x e R fixed H C c p).Nonempty

theorem colored_listed (a : Room P x I R fixed l b r n)
    (sup : ∀ d ∈ C, Supply P x y d R fixed j n r)
    (hp : p ∈ colored G P x y e fixed I l R H C c) :
    Listed P x y c I R fixed l j n r p (H p.1 c) (edgeList P x e R fixed H C c p) := by
  obtain ⟨_,tx,edge,mv,no,ne⟩ := (mem_filter.mp hp).2
  refine ⟨edge,tx,mv,no,ne,?_,?_,?_,?_⟩
  · exact fun _ h => mem_missing.mp (mem_filter.mp h).1
  · exact fun _ h => (mem_filter.mp h).2.2.1
  · exact fun hf _ h => (mem_filter.mp h).2.2.2.1 hf
  exact fun _ h => counted_many a sup tx h

theorem primed_edge (ht : t ∈ primed G P x y e fixed I l) : ∃ i, P.edge x t i := by
  obtain ⟨i,edge,_⟩ := candidate_iff.mp (mem_filter.mp (mem_filter.mp ht).1).1
  exact ⟨i,edge⟩

theorem colored_outside (blank : P.Blank x y) (a : Room P x I R fixed l b r n)
    (sup : ∀ d ∈ C, Supply P x y d R fixed j n r)
    (hp : p ∈ colored G P x y e fixed I l R H C c) : ¬ P.miss x c := by
  have one := colored_listed a sup hp
  obtain ⟨d,hd⟩ := one.labels
  have adj := primed_edge (mem_filter.mp hp).2.1
  exact mt mem_missing.mpr (no_inside_edge blank adj a one.move one.tx one.edge
    one.avoid (one.missing d hd) (one.fresh d hd) (one.count d hd))

theorem colored_bound (h : G.Critical D) (f : Frame G P x y)
    (a : Room P x I R fixed l b r n) (budget : 2*b+j+10 ≤ n)
    (sup : ∀ d ∈ C, Supply P x y d R fixed j n r)
    (e : Fin D) (H : V → Fin D → Finset (Fin D)) (c : Fin D) :
    (colored G P x y e fixed I l R H C c).card ≤ 6*(2*b+1) := by
  by_cases u : (colored G P x y e fixed I l R H C c).Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp u]
  obtain ⟨_,hp⟩ := u
  exact all_edges (K:=fun p => H p.1 c) (L:=edgeList P x e R fixed H C c)
    f.B (fun z => (f.deg z).le.trans (h.cap z)) (colored_outside f.B a sup hp)
    a budget (fun _ => colored_listed a sup)

end
end V6.Joint
