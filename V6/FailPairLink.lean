import V6.FailPair
import V6.FailFirst

/-! The actual first entries recover the restricted pair experiment, including
inside labels, whose recorded endpoints are all stars. -/
namespace V6.FailWalk
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t u : V}
    {d i η : Fin D} {A I : Finset (Fin D)}
    {Z S : Finset V} {W : V → Finset (Fin D)}
    {G : Graph V} {R : Fin D → V → Finset (V × V)} {r b ω : ℝ}

def restrictedRecord (P : Color V D) (x : V) (A I : Finset (Fin D))
    (d : Fin D) (i : I) := if d ∈ A then none else P.record x i d

def penultimate (P : Color V D) (x : V) (A I : Finset (Fin D)) :=
  Aᶜ.filter fun d => ∃ t, (first P x t I d).card + 1 = I.card

omit [Fintype V] in
theorem first_outside (sub : I ⊆ A) (inside : A = P.missing x)
    (h : i ∈ first P x t I d) : d ∉ A := by
  intro c
  obtain ⟨mi,hi⟩ := mem_filter.mp h
  obtain ⟨ne,link,_⟩ := record_spec hi
  exact exclusive ne.symm (link_symm link) (mem_missing.mp (inside ▸ sub mi))
    (mem_missing.mp (inside ▸ c))

omit [Fintype V] in
theorem first_frequency (sub : I ⊆ A) (inside : A = P.missing x)
    (d : Fin D) (t : V) :
    f₁ P x A I d t = (first P x t I d).card/(I.card:ℝ) := by
  rw [f₁,Loss.freq_eq_card,Loss.d,Fintype.card_coe]
  congr 2
  apply card_bij fun i _ => i.val
  · intro i hi
    have h := (mem_filter.mp hi).2
    split at h
    · contradiction
    exact mem_filter.mpr ⟨i.property,h⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro i hi
    obtain ⟨m,h⟩ := mem_filter.mp hi
    refine ⟨⟨i,m⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    simpa only [if_neg (first_outside sub inside hi)] using h

theorem first_linked (sub : I ⊆ A) (inside : A = P.missing x)
    (hm : 11 ≤ I.card) (d : Fin D) :
    (∑ t, linkWeight I.card (first P x t I d).card) =
      Loss.pairMean (Loss.linked (restrictedRecord P x A I d)) := by
  have h₂ : 2 ≤ Fintype.card I := by rw [Fintype.card_coe]; omega
  have hp : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Loss.linked_expect h₂]
  refine sum_congr rfl fun t _ => ?_
  have eq : Loss.d ↥I * Loss.freq (restrictedRecord P x A I d) t =
      (first P x t I d).card := by
    change Loss.d ↥I * f₁ P x A I d t = _
    rw [Loss.d,Fintype.card_coe,first_frequency sub inside,mul_div_cancel₀ _ hp.ne']
  rw [eq]
  simp only [Loss.norm,Loss.d,Fintype.card_coe,linkWeight]

theorem forced_linked_fixed (fail : Fails P x y η true A I Z W) (hm : 11 ≤ I.card)
    (hd : d ∈ P.forcedSet true A Z W) :
    Loss.pairMean (Loss.linked (restrictedRecord P x A I d)) = 1 := by
  obtain ⟨z,hz,h⟩ := mem_biUnion.mp hd
  obtain ⟨out,E,bnd,rec⟩ := fail.endpoints hz h
  have em : E = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero bnd)
  have all (i : I) : restrictedRecord P x A I d i = some z := by
    rw [restrictedRecord,if_neg out]
    exact rec _ i.property (by simp [em])
  have one : Loss.linked (restrictedRecord P x A I d) = fun _ _ => 1 := by
    funext i j
    rw [Loss.linked_some _ (all i),if_pos (all j)]
  rw [one,Loss.pairMean_unif (by rw [Fintype.card_coe]; omega)]

theorem linkWeight_nonneg (hm : 11 ≤ I.card) (n : ℕ) :
    0 ≤ linkWeight I.card n := by
  rcases Nat.eq_zero_or_pos n with rfl|p
  · simp [linkWeight]
  have np : (1:ℝ) ≤ n := by exact_mod_cast p
  have mp : (11:ℝ) ≤ I.card := by exact_mod_cast hm
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    (mul_nonneg (Nat.cast_nonneg _) (by linarith))

end
end V6.FailWalk
