import V6.FailCoverCommonBase

/-! A single round keeps at least an ε/2 fraction by averaging over
the rectangular set of D times the number of inside choices. -/
namespace V6.FailCover
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {U : Type} {D n : ℕ} {A B : Finset (Fin D)} {E F : Finset U}
  {Accept : U → Fin D → Fin D → Prop} {ε : ℝ} {δ i : Fin n → Fin D}


theorem one_round (hp : 0 < ε) (hk : 42 ≤ ε*A.card) (hb : B.card ≤ 10)
    (pos : E.Nonempty) (dense : ∀ p ∈ E, ε*D*A.card ≤ ((pairs A Accept p).card:ℝ)) :
    ∃ d j : Fin D, j ∈ A ∧ d ∉ B ∧ j ∉ B ∧ d ≠ j ∧
      ∃ F ⊆ E, (∀ p ∈ F, Accept p d j) ∧ ε/2*E.card ≤ (F.card:ℝ) := by
  have a : 0 < A.card := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero,mul_zero] at hk
    norm_num at hk
  have ap : (0:ℝ) < A.card := Nat.cast_pos.mpr a
  have dn : 0 < D := a.trans_le ((card_le_univ A).trans_eq (Fintype.card_fin _))
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr dn
  have ep : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr pos)
  let S := support E A Accept B
  let T := (univ : Finset (Fin D)) ×ˢ A
  have ne : T.Nonempty := by
    obtain ⟨j,m⟩ := card_pos.mp a
    exact ⟨(j,j),mem_product.mpr ⟨mem_univ _,m⟩⟩
  obtain ⟨r,hr,best⟩ := exists_max_image T (fun r => (S r).card) ne
  have le : (∑ r ∈ T, (S r).card) ≤ D*A.card*(S r).card := by
    have m := sum_le_card_nsmul T (fun r => (S r).card) _ best
    rw [smul_eq_mul,show T.card = D*A.card by simp [T]] at m
    exact m
  have u := sum_le_sum fun p m => usable_dense hk hb p (dense p m)
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,count_pairs] at u
  have v : (E.card:ℝ)*(ε/2*D*A.card) ≤ D*(A.card:ℝ)*(S r).card := by
    exact u.trans (by exact_mod_cast le)
  have ratio : ε/2*E.card ≤ ((S r).card:ℝ) := by
    apply le_of_mul_le_mul_left _ (mul_pos dp ap)
    exact le_trans (le_of_eq (by ring)) v
  have sn : (S r).Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) ratio))
  obtain ⟨p,m⟩ := sn
  obtain ⟨_,d,j,neq⟩ := mem_filter.mp (mem_filter.mp m).2
  exact ⟨r.1,r.2,(mem_product.mp hr).2,d,j,neq,S r,filter_subset _ _,
    fun p m => (mem_filter.mp (mem_filter.mp (mem_filter.mp m).2).1).2,ratio⟩

theorem extend_inj {a : Fin n → Fin D} {d : Fin D} (inj : Function.Injective a)
    (free : d ∉ univ.image a) :
    Function.Injective (Fin.cons d a : Fin (n+1) → Fin D) := by
  have no (j) : d ≠ a j := fun eq => free (mem_image.mpr ⟨j,mem_univ _,eq.symm⟩)
  intro u v eq
  cases u using Fin.cases <;> cases v using Fin.cases
  · rfl
  · exact (no _ (by simpa using eq)).elim
  · exact (no _ (by simpa using eq.symm)).elim
  · exact congrArg Fin.succ (inj (by simpa using eq))

theorem Common.extend {d j : Fin D} (ok : Common A Accept E δ i)
    (inside : j ∈ A) (df : d ∉ list δ i) (jf : j ∉ list δ i) (dj : d ≠ j)
    (sub : F ⊆ E) (yes : ∀ p ∈ F, Accept p d j) :
    Common A Accept F (Fin.cons d δ) (Fin.cons j i) := by
  rw [list,mem_union,not_or] at df jf
  refine ⟨?_,extend_inj ok.left df.1,extend_inj ok.right jf.2,?_,?_⟩
  · intro a
    cases a using Fin.cases
    · simpa using inside
    · next b => simpa using ok.inside b
  · intro a b
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact dj
    · next k => exact fun eq => df.2 (mem_image.mpr ⟨k,mem_univ _,eq.symm⟩)
    · next k => exact fun eq => jf.1 (mem_image.mpr ⟨k,mem_univ _,eq⟩)
    · exact ok.cross _ _
  · intro p hp a
    cases a using Fin.cases
    · simpa using yes p hp
    · next b => simpa using ok.accept p (sub hp) b

theorem common_rounds (hp : 0 < ε) (hk : 42 ≤ ε*A.card)
    (pos : E.Nonempty) (dense : ∀ p ∈ E, ε*D*A.card ≤ ((pairs A Accept p).card:ℝ))
    (n : ℕ) (hn : n ≤ 6) :
    ∃ F ⊆ E, ∃ δ i : Fin n → Fin D, Common A Accept F δ i ∧
      (ε/2)^n*E.card ≤ (F.card:ℝ) := by
  induction n with
  | zero =>
    refine ⟨E,Subset.refl _,Fin.elim0,Fin.elim0,⟨?_,?_,?_,?_,?_⟩,by simp⟩
    · exact fun j => Fin.elim0 j
    · exact fun j => Fin.elim0 j
    · exact fun j => Fin.elim0 j
    · exact fun j => Fin.elim0 j
    · exact fun _ _ j => Fin.elim0 j
  | succ n ih =>
    obtain ⟨S,sub,δ,i,ok,frac⟩ := ih (by omega)
    have ep : (0:ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr pos)
    have sn : S.Nonempty := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
      (lt_of_lt_of_le (by positivity) frac))
    have sz := (list_size δ i).trans (show 2*n ≤ 10 by omega)
    obtain ⟨d,j,m,df,jf,dj,F,fs,yes,kept⟩ :=
      one_round hp hk sz sn (fun p ps => dense p (sub ps))
    refine ⟨F,fs.trans sub,_,_,ok.extend m df jf dj fs yes,?_⟩
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left frac (by positivity : (0:ℝ) ≤ ε/2)).trans kept)
    exact le_of_eq (by ring)

theorem common_six (hp : 0 < ε) (hk : 42 ≤ ε*A.card)
    (pos : E.Nonempty) (dense : ∀ p ∈ E, ε*D*A.card ≤ ((pairs A Accept p).card:ℝ)) :
    ∃ F ⊆ E, ∃ δ i : Fin 6 → Fin D, Common A Accept F δ i ∧
      (ε/2)^6*E.card ≤ (F.card:ℝ) :=
  common_rounds hp hk pos dense 6 le_rfl

end
end V6.FailCover
