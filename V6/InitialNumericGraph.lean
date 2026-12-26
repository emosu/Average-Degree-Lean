import V6.InitialNumericSum
import V6.InitialRaw
import V6.ShortAvg

/-! The weighted reduction of Section 5, before averaging over the
fixed coloring space. The costs count actual triples of remaining tests. -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {e : Fin D} {F : Finset (Fin D)} {α β : ℝ}

variable {W : V → Finset (Fin D)} {l : V → ℝ} {a : Fin D}

def edgeLabel (P : Color V D) (y z : V) (e : Fin D) : Fin D :=
  if h : P.adj y z then h.choose else e

omit [Fintype V] in
theorem edgeLabel_eq (ha : P.edge y z a) (e : Fin D) : edgeLabel P y z e = a := by
  have h : P.adj y z := ⟨a,ha⟩
  rw [edgeLabel,dif_pos h]
  exact P.uniq h.choose_spec ha

def tripleCount (P : Color V D) (x y : V) (e : Fin D)
    (W : V → Finset (Fin D)) (z : V) : ℝ :=
  (triples P x y z (W z) (edgeLabel P y z e) e).card

theorem triple_step (h : G.Critical D) (hd : 12 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hk : 13 ≤ (P.missing x).card)
    (ea : P.edge y z a) (r : Row.UniformWitness P x y a e (W z))
    (hj : j = 2 ∨ j = 1 ∧ P.miss x a)
    (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ α*D-11)
    (cap : ∀ t, l t ≤ ((G.p D t - 11 : ℕ):ℝ))
    (hl : l x ≤ min (1 - (G.deg x:ℝ)/D) (2/3)*D - 11) :
    T2 G D l z ≤ tripleCount P x y e W z / (D:ℝ)^2 +
      A D (G.deg x) (P.missing x).card j α +
      (G.p D z:ℝ)/D + (W z).card*(α-11*(1/(D:ℝ))) + ((W z \ P.missing z).card:ℝ)/4 := by
  rw [tripleCount,edgeLabel_eq ea]
  exact normalize (j := j) (z := z) (F := W z) (α := α) h hd f he hl
    (raw h hd f he ea r hj hk pos ub cap)

theorem cost_Z (h : G.Critical D) (hd : 12 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hk : 13 ≤ (P.missing x).card)
    (hw : ∀ z ∈ Z P x y e, FailsAt P x y e z (W z)) (hb : 1/4 ≤ β)
    (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ α*D-11)
    (cap : ∀ t, l t ≤ ((G.p D t - 11 : ℕ):ℝ))
    (hl : l x ≤ min (1 - (G.deg x:ℝ)/D) (2/3)*D - 11) :
    (∑ z ∈ Z P x y e, (T2 G D l z + β * G.p D z)) ≤
      (∑ z ∈ Z P x y e, tripleCount P x y e W z) / (D:ℝ)^2 +
      (Z P x y e).card * A D (G.deg x) (P.missing x).card 2 α +
      ((P.outside x e).card:ℝ)/D +
      (2*(α-10*(1/(D:ℝ)))+1/4+β)*(Z P x y e \ P.marks x y).card +
      β*(Saving.R P x e (Z P x y e) ((P.missing x).card - 2)).card := by
  have ha : 0 ≤ α - 11*(1/(D:ℝ)) := by
    have d : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    rw [← mul_div_assoc,mul_one,sub_nonneg,div_le_iff₀ d]
    exact sub_nonneg.mp ((pos x).trans (ub x))
  refine sum_Z f he hk hw ha hb ?_
  intro z hz
  obtain ⟨a,ea,r,_⟩ := hw z hz
  exact triple_step h hd f he hk ea r (.inl rfl) pos ub cap hl

theorem cost_marks (h : G.Critical D) (hd : 12 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hk : 13 ≤ (P.missing x).card)
    (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ α*D-11)
    (cap : ∀ t, l t ≤ ((G.p D t - 11 : ℕ):ℝ))
    (hl : l x ≤ min (1 - (G.deg x:ℝ)/D) (2/3)*D - 11) :
    (∑ z ∈ P.marks x y, (T2 G D l z + (G.p D z:ℝ)/4)) ≤
      (∑ z ∈ P.marks x y, tripleCount P x y e (fun _ => ∅) z) / (D:ℝ)^2 +
      (P.missing x).card * A D (G.deg x) (P.missing x).card 1 α +
      ((P.outside x e).card:ℝ)/D +
      ((Saving.R P x e (P.marks x y) ((P.missing x).card - 1)).card:ℝ)/4 := by
  refine sum_marks f he hk ?_
  intro z hz
  obtain ⟨a,ma,ea⟩ := (mem_filter.mp hz).2
  simpa using triple_step (W := fun _ => ∅) (j := 1) h hd f he hk ea (.inl ⟨ma,rfl⟩)
    (.inr ⟨rfl,ma⟩) pos ub cap hl

end
end V6.DCount.Initial
