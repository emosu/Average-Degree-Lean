import V6.FailFourGlue
import V6.FailSuccessBase
namespace V6.LastArms
open Color Row Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
  {x y z v u t : V} {e a i c ξ : Fin D} {j l : ℕ}
  {K J W F : Finset (Fin D)} {w r : Fin 4 → V} {b d : Fin 4 → Fin D}


open FailCover FailDraw
variable {δ h : Fin 6 → Fin D}

omit [Fintype V] in
theorem supply_six (inj : Function.Injective δ) (inj' : Function.Injective h)
    (cross : ∀ s t, δ s ≠ h t) (ins : ∀ s, h s ∈ P.missing x)
    (ok : ∀ j s, Accepts P x a e W (w j,r j) (δ s) (h s)) :
    Disjoint (list δ h) (insert e (insert a W)) ∧
    ∃ Q, Off P Q x (list δ h) ∧ ∃ J, 6 ≤ J.card ∧ J ⊆ list δ h ∩ P.missing x ∧
      ∀ j, ∀ c ∈ J, Q.miss (r j) c := by
  let f (s : Fin 6) : Finset (Fin D) := {δ s,h s}
  have decomp : list δ h = univ.biUnion f := by
    ext c
    simp [f,list,exists_or,eq_comm]
  have dj (s t) (ne : s ≠ t) : Disjoint (f s) (f t) := by
    simp only [f, disjoint_insert_left,mem_insert,mem_singleton, disjoint_singleton_left]
    exact ⟨not_or.mpr ⟨fun p => ne (inj p),cross s t⟩,
      not_or.mpr ⟨(cross t s).symm,fun p => ne (inj' p)⟩⟩
  rw [decomp]
  constructor
  · refine disjoint_left.mpr ?_
    intro c hc
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hc
    rcases mem_insert.mp hs with rfl|hn
    · exact (ok 0 s).2.1
    rw [mem_singleton.mp hn]
    exact (ok 0 s).2.2.1
  let g (s : Fin 6) := if δ s ∈ P.missing x then P else P.sweep x (h s) (δ s)
  let b (s : Fin 6) := if δ s ∈ P.missing x then δ s else h s
  have off (s) : Off P (g s) x (f s) := by
    unfold g
    split
    · exact ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
    exact Off.sweep P x (by simp [f]) (by simp [f])
  have mem (s) : b s ∈ f s := by unfold b; split <;> simp [f]
  have unique : Function.Injective b := by
    intro s t eq
    by_contra ne
    exact disjoint_left.mp (dj s t ne) (mem s) (eq.symm ▸ mem t)
  obtain ⟨Q,hq,agree⟩ := glue univ off dj
  refine ⟨Q,hq,univ.image b,by rw [card_image_of_injective _ unique]; simp,?_,?_⟩
  · intro c hc
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hc
    refine mem_inter.mpr ⟨mem_biUnion.mpr ⟨s,hs,mem s⟩,?_⟩
    unfold b
    split
    · assumption
    exact ins s
  intro j c hc
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hc
  apply ((agree s hs).miss (mem s)).mp
  unfold g b
  split
  · exact (ok j s).2.2.2.1
  · exact (ok j s).2.2.2.2 (by assumption)

end
end V6.LastArms