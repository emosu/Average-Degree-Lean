import V6.DDest
import V6.DMixFee
import V6.EPBase

/-! At a short-move failure, every missing label outside one witnessing
set accounts for a large endpoint class. The classes at different
failures are disjoint. -/
namespace V6.DCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t v : V} {e a c : Fin D} {F : Finset (Fin D)}

theorem shortV_sub (f : Frame G P x y) (e : Fin D) : shortV P x y e ⊆ G.N x := by
  intro v hv
  obtain ⟨_,edge,_⟩ := (mem_filter.mp hv).2
  exact mem_N.mpr (f.edge edge)

namespace ShortY

/-- Successful vertices of the y-star, with x paid by the direct
destination of the specified missing color e. -/
def sends (P : Color V D) (x y : V) (e : Fin D) (z v : V) :=
  ∃ a, P.edge x v a ∧ ((z=x ∧ a=e) ∨ (P.edge y z a ∧ ShortSuccess P x z a e))

def sent (P : Color V D) (x y : V) (e : Fin D) :=
  (univ : Finset V).filter fun z => ∃ v, sends P x y e z v

def largeAt (P : Color V D) (x z : V) (e : Fin D) :=
  (P.outside x e).filter fun c => (P.missing x).card - 1 ≤ N P x c z

omit [Fintype V] in
private theorem sends_unique (he : P.miss y e) (hz : sends P x y e z v)
    (hw : sends P x y e w v) : z = w := by
  obtain ⟨a,h,za⟩ := hz
  obtain ⟨c,k,wc⟩ := hw
  obtain rfl := P.uniq h k
  rcases za with ⟨rfl,rfl⟩|⟨az,_⟩
  · rcases wc with ⟨cw,_⟩|⟨aw,_⟩
    · exact cw.symm
    exact (he ⟨_,aw⟩).elim
  rcases wc with ⟨_,rfl⟩|⟨aw,_⟩
  · exact (he ⟨_,az⟩).elim
  exact P.det az aw

theorem x_sent (f : Frame G P x y) (he : P.miss y e) : x ∈ sent P x y e := by
  have se : P.sees x e := by
    by_contra h
    exact f.B.block.disj f.B.ne f.B.empty h he
  obtain ⟨v,hv⟩ := se
  exact mem_filter.mpr ⟨mem_univ _,v,e,hv,.inl ⟨rfl,rfl⟩⟩

theorem sent_bound (P : Color V D) (x : V) (he : P.miss y e) :
    (sent P x y e).card ≤ (shortV P x y e).card := by
  have ex (z) (hz : z ∈ sent P x y e) : ∃ v, sends P x y e z v := (mem_filter.mp hz).2
  let f := fun z => if hz : z ∈ sent P x y e then (ex z hz).choose else x
  have hf (z) (hz : z ∈ sent P x y e) : sends P x y e z (f z) := by
    rw [show f z = (ex z hz).choose by unfold f; rw [dif_pos hz]]
    exact (ex z hz).choose_spec
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨a,edge,alt⟩ := hf z hz
    refine mem_filter.mpr ⟨mem_univ _,a,edge,?_⟩
    rcases alt with ⟨_,rfl⟩|h
    · exact .inl he
    exact .inr ⟨z,h⟩
  · intro z hz w hw eq
    have u := hf z hz
    rw [eq] at u
    exact sends_unique he u (hf w hw)

/-- The witness is empty at a mark and costs at most one inside color
in every other case. At a mark we reserve the color of yz instead. -/
private theorem witness (f : Frame G P x y) (he : P.miss y e)
    (ey : P.edge y z a) (hz : z ∉ sent P x y e) :
    ∃ F : Finset (Fin D), F.card ≤ 2 ∧
      ∀ c ∈ P.missing z \ F, c ∈ largeAt P x z e := by
  have base (F : Finset (Fin D)) (fe : e ∉ F)
      (bad : P.miss x a ∨ ¬ P.Free x z a e F)
      (sz : ((insert a F) ∩ P.missing x).card ≤ 1) :
      ∀ c ∈ P.missing z \ F, c ∈ largeAt P x z e := by
    intro c hc
    obtain ⟨m,n⟩ := mem_sdiff.mp hc
    obtain ⟨out,keep⟩ := (failure f.B ey he fe bad).2 c (mem_missing.mp m) n
    refine mem_filter.mpr ⟨out,?_⟩
    have cover : P.missing x ⊆ ((P.missing x).filter fun i => P.record x i c = some z) ∪
        ((insert a F) ∩ P.missing x) := by
      intro i hi
      by_cases w : i ∈ insert a F
      · exact mem_union_right _ (mem_inter.mpr ⟨w,hi⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hi,keep i (mem_missing.mp hi)
        (fun d => w (mem_insert_of_mem d)) (fun d => w (mem_insert.mpr (.inl d)))⟩)
    have lb := (card_le_card cover).trans (card_union_le _ _)
    unfold N
    omega
  by_cases ma : P.miss x a
  · refine ⟨∅,by simp,base ∅ (by simp) (.inl ma) ?_⟩
    exact (card_le_card inter_subset_left).trans (by simp)
  have no : ¬ ShortSuccess P x z a e := by
    intro success
    obtain ⟨v,hv⟩ := not_not.mp ma
    exact hz (mem_filter.mpr ⟨mem_univ _,v,a,hv,.inr ⟨ey,success⟩⟩)
  unfold ShortSuccess at no
  push_neg at no
  obtain ⟨F,_,fe,sz,k,bad⟩ := no
  refine ⟨F,sz,base F fe (.inr bad) ?_⟩
  refine le_trans (card_le_card ?_) k
  intro i hi
  obtain ⟨m,h⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨(mem_insert.mp m).resolve_left (fun eq => ma (eq ▸ mem_missing.mp h)),h⟩

theorem pay (f : Frame G P x y) (he : P.miss y e)
    (hy : z ∈ G.N y) (hz : z ∉ sent P x y e) :
    G.p D z - 2 ≤ (largeAt P x z e).card := by
  have zx : z ≠ x := fun eq => hz (eq.symm ▸ x_sent f he)
  have zy : z ≠ y := fun eq => G.loop (eq ▸ mem_N.mp hy)
  have a : P.adj y z := by
    rcases (f.E _ _).mpr (mem_N.mp hy) with e|e|e
    · exact e
    · exact (f.B.ne e.1.symm).elim
    exact (zx e.1).elim
  obtain ⟨r,ey⟩ := a
  obtain ⟨F,hF,hs⟩ := witness f he ey hz
  have k := card_le_card (show P.missing z \ F ⊆ largeAt P x z e from fun _ h => hs _ h)
  have u := card_sdiff_add_card_inter (P.missing z) F
  have g := (card_le_card (show P.missing z ∩ F ⊆ F from inter_subset_right)).trans hF
  rw [missing_card_other zx zy,f.deg] at u
  unfold Graph.p
  omega

end ShortY
end
end V6.DCount
