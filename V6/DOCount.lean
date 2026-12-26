import V6.DOSecond

/-! Counting all test triples for two distinct outside colors. The first
loss is indexed by δ. Later losses and survivors are indexed by γ after
transporting their whole coloring space by two bijections. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D}
    {x y : V} {g d e i : Fin D} {j : ℕ}

namespace Outside

def fee (P : Color V D) (x : V) (j : ℕ) (g i : Fin D) :=
  residual P x g i + (secondary P x g j i).card

def later (k j : ℕ) (n : V → ℕ) :=
  (k - ∑ t, n t) + ∑ t ∈ EP.big k j n, (k-n t)

theorem fee_total (P : Color V D) (x : V) (j : ℕ) (g : Fin D) :
    ∑ i ∈ P.missing x, fee P x j g i =
      later (P.missing x).card j (N P x g) := by
  unfold fee later
  rw [sum_add_distrib,sum_secondary,sum_residual]

theorem transport (h : P.Blank x y) (it : i ∈ P.missing x) (j : ℕ) (g d : Fin D) :
    (∑ Q : Space P x y, fee (after Q.val x g d i) x j g i) =
      ∑ Q : Space P x y, fee Q.val x j g i :=
  Equiv.sum_comp ((perm h (mem_missing.mp it) d).trans (perm h (mem_missing.mp it) g))
    (fun Q => fee Q.val x j g i)

theorem pair (h : P.Blank x y) (dx : d ∉ P.missing x) (gx : g ∉ P.missing x)
    (gd : g ≠ d) (j : ℕ) (W : Space P x y → Finset V) :
    (∑ Q : Space P x y, ∑ i ∈ P.missing x, (rest Q.val x y j (W Q) g d i).card) ≤
      ∑ Q : Space P x y, later (P.missing x).card j (N Q.val x g) := by
  have miss (Q : Space P x y) : Q.val.missing x = P.missing x := by
    ext i
    simp only [mem_missing,Q.property.2.1]
  calc
    _ ≤ ∑ Q : Space P x y, ∑ i ∈ P.missing x, fee (after Q.val x g d i) x j g i := by
      apply sum_le_sum
      intro Q _
      apply sum_le_sum
      intro i hi
      exact second_fixed (h.transfer Q.property.1) ((miss Q).symm ▸ hi)
        ((miss Q).symm ▸ dx) ((miss Q).symm ▸ gx) gd _ _
    _ = ∑ Q : Space P x y, ∑ i ∈ P.missing x, fee Q.val x j g i := by
      rw [sum_comm,sum_comm (f := fun Q : Space P x y => fun i => fee Q.val x j g i)]
      exact sum_congr rfl fun i hi => transport h hi j g d
    _ = _ := by
      apply sum_congr rfl
      intro Q _
      rw [← miss Q]
      exact fee_total _ _ _ _

theorem color (h : P.Blank x y) (hg : g ∈ P.outside x e)
    (j : ℕ) (W : Space P x y → Finset V) :
    (∑ Q : Space P x y, ∑ d ∈ (P.outside x e).erase g, ∑ i ∈ P.missing x,
      (rest Q.val x y j (W Q) g d i).card) ≤
    ∑ Q : Space P x y, ((P.outside x e).card-1)*later (P.missing x).card j (N Q.val x g) := by
  rw [sum_comm,← mul_sum]
  have gx : g ∉ P.missing x := fun hi => (mem_filter.mp hg).2.1 (mem_missing.mp hi)
  calc
    _ ≤ ∑ _d ∈ (P.outside x e).erase g, ∑ Q : Space P x y,
        later (P.missing x).card j (N Q.val x g) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨dg,dg'⟩ := mem_erase.mp hd
      have dx : d ∉ P.missing x := fun hi => (mem_filter.mp dg').2.1 (mem_missing.mp hi)
      exact pair h dx gx dg.symm j W
    _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem hg]

end Outside

open Outside
theorem count_outside (h : P.Blank x y) (_he : P.miss y e)
    (j : ℕ) (W : Space P x y → Finset V) :
    (∑ Q : Space P x y, ∑ g ∈ P.outside x e, ∑ d ∈ (P.outside x e).erase g,
      ∑ i ∈ P.missing x, (triples Q.val x y j (W Q) g d i).card) ≤
    ∑ Q : Space P x y, ∑ c ∈ P.outside x e, EP.raw (P.missing x).card j
      (P.outside x e).card (W Q).card (N Q.val x c) := by
  have miss (Q : Space P x y) : Q.val.missing x = P.missing x := by
    ext i
    simp only [mem_missing,Q.property.2.1]
  simp only [split_triples,EP.raw,sum_add_distrib]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro Q _
    rw [reverse_order (P.outside x e) (fun g d =>
      ∑ i ∈ P.missing x, (first Q.val x y j (W Q) g d i).card)]
    apply sum_le_sum
    intro d hd
    rw [← miss Q]
    exact first_total Q.val x y j (W Q) _ hd
  · rw [sum_comm, sum_comm (s := (univ : Finset (Space P x y))) (t := P.outside x e)]
    exact sum_le_sum (fun g hg => Outside.color h hg j W)

end
end V6.DCount
