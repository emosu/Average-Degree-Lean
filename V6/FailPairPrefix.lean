import V6.FailPairRow
import V6.FailPrefixFixed

/-! Prefix costs in A₁. The same missing first draw i is used for
the initial conversion and for the first table sweep. -/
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

def Prefix (P : Color V D) (x y : V) (e : Fin D) (A I : Finset (Fin D))
    (n : ℕ) (R : Fin D → V → Finset (V × V)) :=
  ∀ d t, ∀ p ∈ R d t, ∀ g, P.edge p.2 t g →
    ∃ a W, P.edge y p.1 a ∧ a ∉ A ∧ P.witness x y p.1 a e true A I (n+1) W ∧
      a ≠ d ∧ a ≠ g ∧ d ∉ W ∧ g ∉ W

def exceptionSet (P : Color V D) (x : V) (A I : Finset (Fin D)) (i : Fin D) :=
  (penultimate P x A I).filter fun c => ∃ z, first P x z I c = I.erase i

def prev (P : Color V D) (x y : V) (e : Fin D) (A I : Finset (Fin D)) (n : ℕ) :=
  ((P.failures x y e true A I n).card:ℝ)

def extra (P : Color V D) (x : V) (A I : Finset (Fin D)) (i : Fin D) :=
  ((exceptionSet P x A I i).card:ℝ)

def witnesses (R : Fin D → V → Finset (V × V)) (P : Color V D)
    (d g : Fin D) (t : V) := (R d t).filter fun p => P.edge p.2 t g

theorem exception_total (hm : 11 ≤ I.card) (P : Color V D) (x : V) (A : Finset (Fin D)) :
    (∑ i : I, extra P x A I i) ≤ (penultimate P x A I).card := by
  unfold extra
  rw [← Nat.cast_sum,← card_sigma]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun q => q.2)
  · intro q hq
    exact (mem_filter.mp (mem_sigma.mp hq).2).1
  rintro ⟨i,c⟩ h ⟨j,d⟩ k eq
  change c = d at eq
  subst d
  obtain ⟨z,hz⟩ := (mem_filter.mp (mem_sigma.mp h).2).2
  obtain ⟨u,hu⟩ := (mem_filter.mp (mem_sigma.mp k).2).2
  have zu : z = u := penultimate_unique hm
    (d:=c) (P:=P) (x:=x) (by rw [hz,card_erase_add_one i.property])
    (by rw [hu,card_erase_add_one j.property])
  subst u
  have ij : i = j := by
    apply Subtype.ext
    by_contra ne
    have il : i.val ∈ I.erase j.val := mem_erase.mpr ⟨ne,i.property⟩
    rw [← hu,hz] at il
    exact (mem_erase.mp il).1 rfl
  rw [ij]

end
end V6.FailWalk
