import V6.Partition
import V6.Level
import V6.ForcedLimits

/-! Lemma 6.2 on the actual probability space of colorings. The level may
depend on the reserve. Neither estimate needs a hypothesis on its drop. -/
namespace V6.Color
open Finset Loss Real
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y : V}
    {η : Fin D} {A I : Finset (Fin D)} {Z : Finset V} {W : V → Finset (Fin D)}
    {β : ℝ}

theorem Fails.marks_total (h : Fails P x y η false A I Z W)
    (sub : P.marks x y ⊆ Z) (hI : 2 < I.card) (lo : 0 ≤ β) (hi : β ≤ 1) :
    ∑ z ∈ P.marks x y, price β (D - P.deg x y z) ≤ ((P.forcedSet false A Z W).card : ℝ) := by
  have hm : Fails P x y η false A I (P.marks x y) W :=
    ⟨h.blank,h.inside,h.subset,h.all,h.eta,fun z hz => h.size z (sub hz),
      fun z hz => h.atZ z (sub hz)⟩
  refine (hm.marks_only (h.witness_empty sub) hI lo hi).trans ?_
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi'
  obtain ⟨z,hz,hi⟩ := mem_biUnion.mp hi'
  exact mem_biUnion.mpr ⟨z,sub hz,hi⟩

private def at_level (h : P.Blank x y) (he : P.miss y η) (Q : Space P x y)
    (fixed : Bool) (I : Finset (Fin D)) (hi : I ⊆ P.missing x)
    (hu : fixed = false → I = P.missing x) (j : ℕ) :=
  level_fails (h.transfer Q.property.1)
    (show P.missing x = Q.val.missing x by ext i; rw [mem_missing,mem_missing,Q.property.2.1])
    hi hu ((Q.property.2.2 η).mpr he) j

theorem lemma_6_2_unbounded (h : P.Blank x y) (he : P.miss y η) (j : ℕ)
    (hd : P.deg x y x ≤ D) (ha : 2 < (P.missing x).card) (lo : 0 ≤ β) (hi : β ≤ 1) :
    let A := P.missing x
    let Z := fun Q : Space P x y => Q.val.failures x y η false A A j
    ∃ W : Space P x y → V → Finset (Fin D),
    let tf := mean (fun Q : Space P x y =>
      ((Q.val.forcedSet false A (Z Q) (W Q)).card : ℝ)) / D
    let q := mean (fun Q : Space P x y => ((Q.val.destSet x y (Z Q)).card : ℝ)) / D
    let B1 := mean (fun Q : Space P x y => ((Q.val.seen (Z Q) (W Q)).card : ℝ)) / D
    (∀ Q, Fails Q.val x y η false A A (Z Q) (W Q) ∧
      ∀ z ∈ Z Q, ∀ a, Q.val.edge y z a → Q.val.witness x y z a η false A A j (W Q z)) ∧
    tf ≤ P.linkedRate x y A + 2 / A.card ∧
    mean (fun Q : Space P x y => ∑ z ∈ Z Q, price β (D - P.deg x y z)) / D ≤
      tf + β * ((P.deg x y x : ℝ)/D - q - B1) ∧
    ∀ Q : Space P x y, ∑ z ∈ Q.val.marks x y, price β (D - Q.val.deg x y z) ≤
      ((Q.val.forcedSet false A (Z Q) (W Q)).card : ℝ) := by
  intro A Z
  let r := fun Q => at_level h he Q false A (Subset.refl _) (fun _ => rfl) j
  let W := fun Q => (r Q).choose
  have H (Q) : Fails Q.val x y η false A A (Z Q) (W Q) := (r Q).choose_spec.1
  have sub (Q : Space P x y) : Q.val.marks x y ⊆ Z Q :=
    marks_subset_failures _ _ _ _ _ _ _
  refine ⟨W,fun Q => (r Q).choose_spec,forced_rate_unbounded ha.le Z W H,?_,
    fun Q => (H Q).marks_total (sub Q) ha lo hi⟩
  have b := price_unbounded hd ha Z W H sub lo hi
  rw [← destSet_rate Z W H sub] at b
  exact b

theorem lemma_6_2_fixed (h : P.Blank x y) (he : P.miss y η)
    (j : Finset ↥(P.missing x) → ℕ) (hd : 2 ≤ D) (ha : 5 ≤ (P.missing x).card)
    (good : (∑ z ∈ P.allNbr x y y, ((D - P.deg x y z : ℕ) : ℝ)) ≤ (D : ℝ)*log D)
    (hi : β ≤ 1) :
    let A := P.missing x
    let Z := fun (Q : Space P x y) (S : Finset ↥(P.missing x)) =>
      Q.val.failures x y η true A (labels S) (j S)
    let R := reservations (P.missing x)
    ∃ W : Space P x y → Finset ↥(P.missing x) → V → Finset (Fin D),
    let tf := mean (fun Q : Space P x y =>
      (∑ S ∈ R, ((Q.val.forcedSet true A (Z Q S) (W Q S)).card : ℝ)) / R.card) / D
    (∀ Q S, Fails Q.val x y η true A (labels S) (Z Q S) (W Q S) ∧
      ∀ z ∈ Z Q S, ∀ a, Q.val.edge y z a → Q.val.witness x y z a η true A (labels S) (j S) (W Q S z)) ∧
    tf ≤ P.linkedRate x y A ∧
    mean (fun Q : Space P x y =>
      (∑ S ∈ R, ∑ z ∈ Z Q S, price β (D - P.deg x y z)) / R.card) / D ≤
      tf + (P.missing x).card * (log D + 13*Real.sqrt D) / D := by
  intro A Z R
  have sub (S : Finset ↥(P.missing x)) : labels S ⊆ P.missing x := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact t.property
  let r := fun Q S => at_level h he Q true (labels S) (sub S) (by simp) (j S)
  let W := fun Q S => (r Q S).choose
  have H (Q S) (_ : S ∈ R) : Fails Q.val x y η true A (labels S) (Z Q S) (W Q S) :=
    (r Q S).choose_spec.1
  exact ⟨W,fun Q S => (r Q S).choose_spec,forced_rate_fixed ha Z W H,
    price_fixed h hd (by omega) good Z W H hi⟩

end
end V6.Color
