import V6.FailPairFixed
import V6.RetainPost

/-! A₂. For fixed colors the terminal uniquely recovers w and z in
the coloring after the full preparation. -/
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

theorem rate_filter (I : Finset (Fin D)) (q : Fin D × Fin D → Prop) [DecidablePred q] :
    rate I (I.offDiag.filter q) =
      pairMean (fun i j : I => if q (i,j) then 1 else 0) := by
  unfold rate pairMean
  rw [pairSum_eq]
  have h (f : Fin D → ℝ) : (∑ i : I, f i) = ∑ i ∈ I, f i :=
    (sum_subtype I (fun _ => Iff.rfl) f).symm
  unfold offDiag
  rw [← sum_boole,sum_filter,sum_product,
    h (fun i => ∑ j : I, if q (i,j) then 1 else 0),
    h (fun i => if q (i,i) then 1 else 0),
    ← sum_sub_distrib]
  simp only [Loss.norm,Loss.d,Fintype.card_coe]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [h (fun j => if q (i,j) then 1 else 0),← add_sum_erase _ _ hi,
    ← add_sum_erase _ (fun j => if q (i,j) then (1:ℝ) else 0) hi]
  simp only [ne_eq,not_true_eq_false,if_false,zero_add,add_sub_cancel_left]
  exact sum_congr rfl fun j hj => if_pos (mem_erase.mp hj).1.symm

def rowRun (P : Color V D) (x : V) (I : Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) (d g β : Fin D) (i j : I) :=
  ∑ t, ∑ p ∈ R d t, if t ≠ x ∧
    Retain.UnpaidLoss (finish P x d i g j) x p.1 p.2 t β i j then 1 else (0:ℝ)

theorem rowRun_le (P : Color V D) (x : V) (I : Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) (d g β : Fin D) (i j : I) :
    rowRun P x I R d g β i j ≤ ((Late.lost (finish P x d i g j) x β j i).card:ℝ) := by
  let B := finish P x d i g j
  let pred (t) (p : V × V) := t ≠ x ∧ Retain.UnpaidLoss B x p.1 p.2 t β i j
  have one (t) :
      (∑ p ∈ R d t, if pred t p then 1 else (0:ℝ)) ≤
      (if t ∈ Late.lost B x β j i then 1 else 0) := by
    rw [sum_boole]
    split
    · apply Nat.cast_le_one.mpr
      refine card_le_one.mpr fun p hp q hq => ?_
      obtain ⟨_,p₁,p₂,_⟩ := (mem_filter.mp hp).2
      obtain ⟨_,q₁,q₂,_⟩ := (mem_filter.mp hq).2
      have eq := B.det (B.symm p₂) (B.symm q₂)
      exact Prod.ext (B.det (B.symm p₁) (eq.symm ▸ B.symm q₁)) eq
    · rename_i no
      rw [show (R d t).filter (pred t) = ∅ by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨p,hp⟩
        obtain ⟨tx,_,_,miss,loss⟩ := (mem_filter.mp hp).2
        exact no (mem_filter.mpr ⟨mem_univ _,tx,miss,loss⟩)]
      simp
  have s := sum_le_sum (s := univ) fun t _ => one t
  rw [sum_boole,filter_mem_eq_inter,univ_inter] at s
  exact s

end
end V6.FailWalk
