import V6.JointOffer
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}

variable {n : ℕ}

omit [Fintype V] in
theorem initial_offer (off : ¬ P.link i c x t) (miss : P.miss t c)
    (fixed : Bool) (j n : ℕ) : Offer P x t c i fixed j n := by
  intro B _
  refine ⟨P.sweep x i c,∅,by simp,by simp,by simp,?_,(off_path off).2.mpr miss⟩
  exact Row.Off.sweep P x (by simp) (by simp)

omit [Fintype V] in
theorem both_off (mi : P.miss x i) (mc : P.miss x c) (tx : t ≠ x) : ¬ P.link i c x t := by
  intro h
  apply tx
  clear tx
  induction h with
  | refl => rfl
  | tail _ e ih =>
    rw [ih] at e
    exact (e.elim (fun a => mi ⟨_,a⟩) (fun a => mc ⟨_,a⟩)).elim

theorem outside_offers (tx : t ≠ x) (mi : P.miss t c) (hc : c ∉ P.missing x)
    (sub : R ⊆ P.missing x) (fixed : Bool) (j n : ℕ) :
    available P x t c R ⊆ targets P x t c R fixed j n := by
  intro i hi
  obtain ⟨ir,ex⟩ := mem_filter.mp hi
  have ai := sub ir
  have off : ¬ P.link i c x t := fun hl =>
    ex (record_of (mem_missing.mp ai) (fun mc => hc (mem_missing.mpr mc)) tx hl mi)
  exact mem_filter.mpr ⟨ir,fun e => hc (e ▸ ai),initial_offer off mi fixed j n⟩

omit [Fintype V] in
theorem inside_offers (tx : t ≠ x) (mi : P.miss t c) (hc : c ∈ P.missing x)
    (j n : ℕ) :
    (P.missing x).erase c ⊆ targets P x t c (P.missing x) false j n := by
  intro i hi
  obtain ⟨ne,im⟩ := mem_erase.mp hi
  exact mem_filter.mpr ⟨im,ne,
    initial_offer (both_off (mem_missing.mp im) (mem_missing.mp hc) tx) mi false j n⟩

theorem fixed_offers (tx : t ≠ x) (mi : P.miss t c) (hc : c ∉ P.missing x)
    (sub : R ⊆ P.missing x) (size : R.card = 3) (ok : eligible P x t c R)
    (j n : ℕ) : 2 ≤ (targets P x t c R true j n).card := by
  have h := card_le_card (outside_offers tx mi hc sub true j n)
  unfold eligible at ok
  omega

theorem large_offers (tx : t ≠ x) (mi : P.miss t c) (size : 2 ≤ (P.missing x).card)
    (ok : c ∈ P.missing x ∨ eligible P x t c (P.missing x)) (j n : ℕ) :
    (P.missing x).card < 3 * (targets P x t c (P.missing x) false j n).card := by
  by_cases mc : c ∈ P.missing x
  · have u := card_le_card (inside_offers tx mi mc j n)
    rw [card_erase_of_mem mc] at u
    omega
  have u := card_le_card (outside_offers tx mi mc (Subset.rfl) false j n)
  have w := ok.resolve_left mc
  unfold eligible at w
  omega


end
end V6.Joint
