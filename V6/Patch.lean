import V6.RowMove

/-! A pair of palette-disjoint changes can be applied simultaneously.
The proof keeps the exact support of each changed palette. -/
namespace V6.Row
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P Q R : Color V D} {x : V}
    {K J : Finset (Fin D)}

theorem Off.miss (h : Off P Q x K) {i : Fin D} {t : V} (n : i ∉ K) :
    Q.miss t i ↔ P.miss t i :=
  not_congr (exists_congr fun v => h.keep t v i n)

private theorem support (u : Off P Q x K) : SamePart K P Q := by
  intro a b
  constructor
  · rintro ⟨i,hi,ei⟩
    obtain ⟨j,ej⟩ := (u.adj a b).mpr ⟨i,ei⟩
    refine ⟨j,?_,ej⟩
    by_contra hn
    exact hn (P.uniq ei ((u.keep a b j hn).mp ej) ▸ hi)
  · rintro ⟨j,hj,ej⟩
    obtain ⟨i,ei⟩ := (u.adj a b).mp ⟨j,ej⟩
    refine ⟨i,?_,ei⟩
    by_contra hn
    exact hn (Q.uniq ej ((u.keep a b i hn).mpr ei) ▸ hj)

theorem Off.patch (u : Off P Q x K) (v : Off P R x J) (dj : Disjoint K J) :
    ∃ T : Color V D, Off Q T x J ∧ Off R T x K := by
  have agree : Agree K P R := fun a b i hi =>
    (v.keep a b i (disjoint_left.mp dj hi)).symm
  have same : SamePart K Q R := fun a b =>
    ((support u) a b).symm.trans (agree.support a b)
  have no {a b i j} (hi : i ∈ K) (hj : j ∉ K)
      (eq : Q.edge a b i) (er : R.edge a b j) : False := by
    obtain ⟨k,hk,ek⟩ := (same a b).mp ⟨i,hi,eq⟩
    exact hj (R.uniq ek er ▸ hk)
  let T : Color V D := {
    edge := fun a b i => if i ∈ K then Q.edge a b i else R.edge a b i
    symm := by
      intro a b i h
      split at h <;> rename_i c
      · rw [if_pos c]; exact Q.symm h
      · rw [if_neg c]; exact R.symm h
    loop := by
      intro a i h
      split at h
      · exact Q.loop h
      · exact R.loop h
    det := by
      intro a b c i h g
      split at h <;> rename_i m
      · rw [if_pos m] at g; exact Q.det h g
      · rw [if_neg m] at g; exact R.det h g
    uniq := by
      intro a b i j h g
      split at h <;> split at g
      · exact Q.uniq h g
      · exact (no (by assumption) (by assumption) h g).elim
      · exact (no (by assumption) (by assumption) g h).elim
      · exact R.uniq h g }
  have adjR (a b) : T.adj a b ↔ R.adj a b := by
    change (∃ i, if i ∈ K then Q.edge a b i else R.edge a b i) ↔ R.adj a b
    constructor
    · rintro ⟨i,e⟩
      split at e
      · obtain ⟨j,_,ej⟩ := (same a b).mp ⟨i,by assumption,e⟩
        exact ⟨j,ej⟩
      · exact ⟨i,e⟩
    · rintro ⟨i,e⟩
      by_cases hi : i ∈ K
      · obtain ⟨j,hj,ej⟩ := (same a b).mpr ⟨i,hi,e⟩
        exact ⟨j,by rwa [if_pos hj]⟩
      exact ⟨i,by rwa [if_neg hi]⟩
  have sx (a i) : T.edge x a i ↔ P.edge x a i := by
    by_cases hi : i ∈ K
    · simpa only [T,if_pos hi] using u.star a i
    · simpa only [T,if_neg hi] using v.star a i
  refine ⟨T,⟨fun a b => (adjR a b).trans ((v.adj a b).trans (u.adj a b).symm),
      ?_,fun a i => (sx a i).trans (u.star a i).symm⟩,
    ⟨adjR,?_,fun a i => (sx a i).trans (v.star a i).symm⟩⟩
  · intro a b i n
    by_cases hi : i ∈ K
    · simp only [T,if_pos hi]
    simpa only [T,if_neg hi] using (v.keep a b i n).trans (u.keep a b i hi).symm
  · intro a b i n
    simp only [T,if_neg n]

end
end V6.Row
