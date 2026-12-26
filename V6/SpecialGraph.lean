import V6.SpecialCount
import V6.FanStep
import Mathlib.Tactic.Linarith

/-! The two values of n₀ and the degree bound for special tests. -/
namespace V6.Row.Retain
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P B : Color V D} {x y z w t : V}
  {F I O C H K : Finset (Fin D)} {a e g d : Fin D} {n : ℕ}

open Graph Graph.Chain
variable {G : Graph V} {j : ℕ}

omit [Fintype V] in
theorem available_inside (h : P.Blank x y) (he : P.miss y e)
    (hw : UniformWitness P x y a e F) (hj : j = 2 ∨ j = 1 ∧ P.miss x a) :
    (P.missing x).card - j ≤ (P.missing x \ insert e (insert a F)).card := by
  have ne : e ∉ P.missing x := fun m => h.block.disj h.ne h.empty (mem_missing.mp m) he
  have cap : (P.missing x ∩ insert e (insert a F)).card ≤ j := by
    rcases hw with ⟨_,rfl⟩|⟨sa,_,_,small,_⟩
    · have sub : P.missing x ∩ insert e (insert a (∅ : Finset (Fin D))) ⊆ {a} := by
        intro i hi
        obtain ⟨mi,ci⟩ := mem_inter.mp hi
        exact (mem_insert.mp ci).resolve_left (fun eq => ne (eq ▸ mi))
      have b := card_le_card sub
      rw [card_singleton] at b
      rcases hj with rfl|⟨rfl,_⟩ <;> omega
    · have sub : P.missing x ∩ insert e (insert a F) ⊆ F := by
        intro i hi
        obtain ⟨mi,ci⟩ := mem_inter.mp hi
        rcases mem_insert.mp ci with rfl|ci
        · exact (ne mi).elim
        rcases mem_insert.mp ci with rfl|ci
        · exact (mem_missing.mp mi sa).elim
        exact ci
      have eq := hj.resolve_right (fun r => r.2 sa)
      exact eq.symm ▸ (card_le_card sub).trans small
  have q := card_sdiff_add_card_inter (P.missing x) (insert e (insert a F))
  omega

theorem outside_degree (f : Frame G P x y) (e : Fin D) :
    (P.outside x e).card ≤ G.deg x := by
  have dis : Disjoint (P.outside x e) (P.missing x) :=
    disjoint_left.mpr fun _ ho hm => (mem_filter.mp ho).2.1 (mem_missing.mp hm)
  have b := card_le_card (subset_univ (P.outside x e ∪ P.missing x))
  rw [card_union_of_disjoint dis,card_univ,Fintype.card_fin,missing_card] at b
  rw [← f.deg,deg_start f.B.empty]
  omega

theorem specials_degree (f : Frame G P x y) (z : V)
    (hn : n ≤ (P.missing x \ insert e (insert a F)).card) (large : 6 < n) :
    ((specials P x y z a e F).card : ℝ) ≤
    2 * ((P.missing x).card : ℝ) * (G.deg x : ℝ) / ((n : ℝ) - 6) := by
  have b := (specials_bound y z hn).trans (Nat.mul_le_mul_left _ (outside_degree f e))
  have pos : (6 : ℝ) < n := by exact_mod_cast large
  apply (le_div_iff₀ (sub_pos.mpr pos)).mpr
  rw [mul_comm,← Nat.cast_ofNat (R := ℝ) (n := 6),← Nat.cast_sub large.le]
  exact_mod_cast b

theorem specials_graph (f : Frame G P x y) (he : P.miss y e)
    (hw : UniformWitness P x y a e F) (hj : j = 2 ∨ j = 1 ∧ P.miss x a)
    (hk : 13 ≤ (P.missing x).card) (z : V) :
    ((specials P x y z a e F).card : ℝ) ≤
    2 * ((P.missing x).card : ℝ) * (G.deg x : ℝ) /
      (((P.missing x).card : ℝ) - j - 6) := by
  have small : j ≤ 2 := by rcases hj with rfl|⟨rfl,_⟩ <;> decide
  rw [← Nat.cast_sub (show j ≤ (P.missing x).card by omega)]
  exact specials_degree f z (available_inside f.B he hw hj) (by omega)

theorem specials_scaled (f : Frame G P x y) (he : P.miss y e)
    (hw : UniformWitness P x y a e F) (hj : j = 2 ∨ j = 1 ∧ P.miss x a)
    (hk : 13 ≤ (P.missing x).card) (z : V) :
    ((specials P x y z a e F).card : ℝ) ≤
    2 * ((P.missing x).card : ℝ) * ((G.deg x : ℝ) / D) * D /
      (((P.missing x).card : ℝ) - j - 6) := by
  have hD : (0 : ℝ) < D := by
    have b := card_le_card (subset_univ (P.missing x))
    rw [card_univ,Fintype.card_fin] at b
    exact_mod_cast (by omega : 0 < D)
  rw [mul_assoc _ ((G.deg x : ℝ) / D),div_mul_cancel₀ _ hD.ne']
  exact specials_graph f he hw hj hk z

end
end V6.Row.Retain
