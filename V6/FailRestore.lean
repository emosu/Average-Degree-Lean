import V6.FailRestoreHits
import V6.JointAbsences
namespace V6.Restore
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}
variable {ν β c i : Fin D} {B : Finset (Fin D)} {w : V}

theorem trial_upper (P : Color V D) (x : V) (β : Fin D) (T : Finset V) :
    (∑ t ∈ T, (trials P x β t).card) ≤ D*(P.missing x).card * 2 := by
  let F := (univ : Finset (Fin D)) ×ˢ P.missing x
  have one (p : Fin D × Fin D) :
      (∑ t ∈ T, if t ∈ stops P x β p.1 p.2 then 1 else 0) ≤ 2 := by
    rw [sum_boole]
    exact (card_le_card (fun _ hu => (mem_filter.mp hu).2)).trans (stops_small _ _ _ _ _)
  have h := sum_le_sum (s:=F) (fun p _ => one p)
  rw [sum_comm,sum_const,smul_eq_mul,show F.card = D*(P.missing x).card by
    simp [F]] at h
  simp only [sum_boole] at h
  exact h

def heavy (P : Color V D) (x : V) (β : Fin D) (p : ℕ) :=
  univ.filter fun t => p ≤ (P.missing t).card ∧ ∃ ν, bad P x t β ν

def pairs (P : Color V D) (x : V) (β : Fin D) (p : ℕ) :=
  (heavy P x β p).sigma fun t => univ.filter (bad P x t β)

/-- Simultaneous double count. For each trial the first protected path
and the second protected path have at most one other endpoint each. -/
theorem exceptional_pairs (hb : β ∉ P.missing x) (p : ℕ) :
    (pairs P x β p).card * ((p-100)*((P.missing x).card-100)) ≤
      D*(P.missing x).card*200 := by
  let T := heavy P x β p
  let cost := (p-100)*((P.missing x).card-100)
  have sub : (pairs P x β p).card ≤ T.card*100 := by
    rw [pairs,card_sigma]
    simpa [T] using sum_le_sum (s:=T) (fun t _ => bad_labels P x t β)
  have one (t : V) (ht : t ∈ T) : cost ≤ (trials P x β t).card := by
    obtain ⟨low,i,fail⟩ := (mem_filter.mp ht).2
    exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right low 100)) (trial_lower hb fail)
  have h := (sum_le_sum one).trans (trial_upper P x β T)
  rw [sum_const,smul_eq_mul] at h
  calc
    _ ≤ T.card*100*cost := Nat.mul_le_mul_right cost sub
    _ = T.card*cost*100 := by ring
    _ ≤ D*(P.missing x).card*2*100 := Nat.mul_le_mul_right 100 h
    _ = _ := by ring

theorem exceptional_large (hb : β ∉ P.missing x) (p : ℕ) (ph : 200 ≤ p)
    (kh : 200 ≤ (P.missing x).card) :
    (pairs P x β p).card * p ≤ 800*D := by
  let k := (P.missing x).card
  have h := exceptional_pairs hb p
  have a : p ≤ 2*(p-100) := by omega
  have b : k ≤ 2*(k-100) := by unfold k; omega
  apply Nat.le_of_mul_le_mul_right _ (by unfold k; omega : 0 < k)
  calc
    _ = (pairs P x β p).card * (p*k) := by ring
    _ ≤ (pairs P x β p).card * (2*(p-100)*(2*(k-100))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul a b)
    _ = (pairs P x β p).card * ((p-100)*(k-100))*4 := by ring
    _ ≤ D*k*200*4 := Nat.mul_le_mul_right 4 h
    _ = _ := by ring

end
end V6.Restore