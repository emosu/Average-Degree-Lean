import V6.InitialSum
import V6.InitialTest
import V6.Retain

/-! Section 5. Two budget units are available in rows of outside color,
one in the other ordinary rows. The y row contributes no extra cost. -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset Row Row.Retain
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w : V} {e a β : Fin D} {F Q : Finset (Fin D)}

def allow (P : Color V D) (x y z w : V) (e : Fin D) : ℕ :=
  if w = x ∨ w = y then 0 else if w ∈ painted P z (P.outside x e) then 2 else 1

theorem allow_size (r : Base P x y z w a e β F) (s : Selected P x y z w a e β F Q) :
    Q.card ≤ allow P x y z w e := by
  rw [allow,if_neg (not_or.mpr ⟨r.xw.symm,r.yw.symm⟩)]
  split
  · exact s.size
  rename_i np
  apply s.initial
  by_cases be : β = e
  · exact mem_insert.mpr (.inl be)
  have mx : P.miss x β := by
    by_contra nm
    exact np (mem_filter.mpr ⟨mem_univ _,β,mem_filter.mpr ⟨mem_univ _,nm,be⟩,r.zw⟩)
  exact mem_insert_of_mem (mem_missing.mpr mx)

theorem y_mem_rows (f : Frame G P x y) (ea : P.edge y z a)
    (hw : Row.UniformWitness P x y a e F) : y ∈ rows G P z F := by
  have na : a ∉ F := by
    rcases hw with ⟨_,rfl⟩|⟨_,na,_⟩
    · simp
    · exact na
  refine mem_sdiff.mpr ⟨mem_N.mpr (f.edge (P.symm ea)),?_⟩
  intro py
  obtain ⟨b,hb,eb⟩ := (mem_filter.mp py).2
  exact na (P.uniq eb (P.symm ea) ▸ hb)

theorem allow_sum (h : G.Critical D) (f : Frame G P x y) (_he : P.miss y e)
    (ea : P.edge y z a) (hw : Row.UniformWitness P x y a e F) (B : ℝ) (hB : 0 ≤ B) :
    (∑ w ∈ rows G P z F, (allow P x y z w e : ℝ) * B) +
      (if x ∈ rows G P z F then 3*B else 0) ≤
      ((D:ℝ) + 1 + (P.outside x e).card)*B := by
  let U := rows G P z F
  have yU : y ∈ U := y_mem_rows f ea hw
  have step (w : V) (_ : w ∈ U) :
      (allow P x y z w e : ℝ) * B + (if w=x then B else 0) + (if w=y then B else 0) ≤
        B + (if w ∈ painted P z (P.outside x e) then B else 0) := by
    by_cases wx : w = x
    · subst w
      simp only [allow,eq_self,true_or,if_true,f.B.ne,if_false,Nat.cast_zero]
      split <;> linarith
    by_cases wy : w = y
    · subst w
      simp only [allow,wx,eq_self,or_true,if_true,if_false,Nat.cast_zero]
      split <;> linarith
    simp only [allow,wx,wy,or_self,if_false]
    split <;> norm_num
    linarith
  have q := sum_le_sum step
  simp only [sum_add_distrib] at q
  rw [onepay U x (fun _ => B),onepay U y (fun _ => B),if_pos yU,
    sum_const,nsmul_eq_mul] at q
  have b : (U.card : ℝ) ≤ D := Nat.cast_le.mpr
    ((card_le_card (show U ⊆ G.N z from sdiff_subset)).trans (h.cap z))
  have k := q.trans (add_le_add (mul_le_mul_of_nonneg_right b hB)
    (paint_pay (l := fun _ => B) (fun _ => hB) (fun _ => le_rfl) P z (P.outside x e) U))
  change (∑ w ∈ U, (allow P x y z w e : ℝ) * B) + (if x ∈ U then 3*B else 0) ≤ _
  split_ifs at k ⊢ <;> linarith

end
end V6.DCount.Initial