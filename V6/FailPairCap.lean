import V6.FailPairPrefix

/-! The two prefix multiplicity bounds required by the sweep lemma:
one before the first sweep and one in its image. -/
namespace V6.FailWalk
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t u : V}
    {d i η : Fin D} {A I : Finset (Fin D)}
    {Z S : Finset V} {W : V → Finset (Fin D)}
    {G : Graph V} {R : Fin D → V → Finset (V × V)} {r b ω : ℝ}
open Row DCount
variable {z w : V} {β g j : Fin D} {p : V × V}
open Loss
variable {F : Space P x y → Fin D → V → Finset (V × V)}

variable {n : ℕ} {Q : Color V D}

theorem Prefix.exception (h : Prefix P x y η A I n R) (ha : A = P.missing x)
    (sub : I ⊆ A) (hi : i ∈ I) (do' : d ∈ Aᶜ) (go : g ∈ Aᶜ)
    (off : Off P Q x ({i} ∪ {d,g}))
    (hp : p ∈ witnesses R P d g t)
    (gone : p.1 ∉ Q.failures x y η true A I n) :
    ∃ c ∈ exceptionSet Q x A I i, first Q x p.1 I c = I.erase i := by
  obtain ⟨mem,ed⟩ := mem_filter.mp hp
  obtain ⟨a,U,az,oa,wit,ad,ag,du,gu⟩ := h d t p mem g ed
  have ia := sub hi
  have iw : i ∉ U := by
    rcases wit with ⟨_,rfl⟩|⟨_,c,rfl,hc,_⟩
    · simp
    exact fun m => (hc.2.2 rfl).1 (mem_singleton.mp m ▸ ia)
  have stage : Stage P Q x A ((A \ I) ∪ U) {i} {d,g} 1 2 :=
    ⟨off,singleton_subset_iff.mpr ia,by simp [mem_compl.mp do',mem_compl.mp go],
     by simp [hi,iw], by simp [du,gu,mem_compl.mp do',mem_compl.mp go],
     by simp,(card_insert_le _ _).trans (by simp)⟩
  have ai : a ≠ i := fun e => oa (e.symm ▸ ia)
  obtain ⟨c,_,hc,_,eq⟩ := Persist.fixed_exception ha sub hi wit az oa stage
    (by simp [ai,ad,ag]) Subset.rfl gone
  exact ⟨c,mem_filter.mpr ⟨hc,p.1,eq⟩,eq⟩

theorem Prefix.capacity (h : Prefix P x y η A I n R) (ha : A = P.missing x)
    (sub : I ⊆ A) (hm : 11 ≤ I.card) (hi : i ∈ I) (do' : d ∈ Aᶜ) (go : g ∈ Aᶜ)
    (off : Off P Q x ({i} ∪ {d,g})) (t : V) :
    ((witnesses R P d g t).card:ℝ) ≤ prev Q x y η A I n + extra Q x A I i := by
  let F := Q.failures x y η true A I n
  let U := witnesses R P d g t
  let B := U.filter fun p => p.1 ∉ F
  have inj (p q) (hp : p ∈ U) (hq : q ∈ U) (eq : p.1 = q.1) : p = q :=
    Prod.ext eq (P.det (P.symm (mem_filter.mp hp).2) (P.symm (mem_filter.mp hq).2))
  have small : (U \ B).card ≤ F.card := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_)
      (fun p hp q hq => inj p q (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1)
    exact of_not_not fun np => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,np⟩)
  have ex (p) (hp : p ∈ B) := h.exception ha sub hi do' go off
    (mem_filter.mp hp).1 (mem_filter.mp hp).2
  let f (p) := if hp : p ∈ B then (ex p hp).choose else d
  have spec (p) (hp : p ∈ B) : f p ∈ exceptionSet Q x A I i ∧
      first Q x p.1 I (f p) = I.erase i := by
    simpa only [f,dif_pos hp] using (ex p hp).choose_spec
  have cap : B.card ≤ (exceptionSet Q x A I i).card := by
    refine card_le_card_of_injOn f (fun p hp => (spec p hp).1) ?_
    intro p hp q hq eq
    refine inj p q (mem_filter.mp hp).1 (mem_filter.mp hq).1 ?_
    apply penultimate_unique (P:=Q) (d:=f p) (x:=x) hm
    · rw [(spec p hp).2,card_erase_add_one hi]
    rw [eq,(spec q hq).2,card_erase_add_one hi]
  have le := (card_le_card_sdiff_add_card (s:=U) (t:=B)).trans (Nat.add_le_add small cap)
  unfold prev extra
  exact_mod_cast le

end
end V6.FailWalk
