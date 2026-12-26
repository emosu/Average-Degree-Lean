import V6.DDest
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Cover the weight at every nonomitted edge by its ordered tests. -/
namespace V6.DCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}

def tests (P : Color V D) (x v : V) (e : Fin D) : Finset (Fin D × Fin D) :=
  univ.filter fun p => Eligible P x v e p.1 p.2 ∧ Trial P x v p.1 p.2

def kept (G : Graph V) (P : Color V D) (x v : V) (e : Fin D) :=
  (G.N v).filter fun t => t ≠ x ∧ ¬ P.edge v t e

private theorem kept_edge (f : Frame G P x y) (hv : P.edge x v a)
    (ht : t ∈ kept G P x v e) : ∃ g, P.edge v t g := by
  obtain ⟨hm,ne,_⟩ := mem_filter.mp ht
  have adj := (f.E v t).mpr (mem_N.mp hm)
  exact adj.resolve_right fun r => r.elim
    (fun k => adj_ne (P := P) ⟨_,hv⟩ k.1.symm) (fun k => ne k.1)

theorem cover_tests (f : Frame G P x y) (hv : P.edge x v a) (e : Fin D) :
    (∑ t ∈ kept G P x v e, (P.missing t \ {a,e}).card) ≤ (tests P x v e).card := by
  let T := kept G P x v e
  let col := fun t => if ht : t ∈ T then (kept_edge f hv ht).choose else e
  have ec (t) (ht : t ∈ T) : P.edge v t (col t) := by
    rw [show col t = _ from dif_pos ht]
    exact (kept_edge f hv ht).choose_spec
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p : Σ _ : V, Fin D => (col p.1,p.2))
  · rintro ⟨t,d⟩ h
    obtain ⟨ht,hd⟩ := mem_sigma.mp h
    have ed := ec t ht
    have ht' := (mem_filter.mp ht).2
    have md : P.miss t d := mem_missing.mp (mem_sdiff.mp hd).1
    have nd : d ∉ ({a,e} : Finset (Fin D)) := (mem_sdiff.mp hd).2
    change t ≠ x ∧ _ at ht'
    refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_,?_,?_,?_⟩, t,ht'.1,ed,md⟩
    · exact fun eq => md ⟨v, by rw [← show col t = d from eq]; exact P.symm ed⟩
    · intro eq
      exact ht'.2 ((show col t = e from eq) ▸ ed)
    · intro eq; exact nd (by simp [show d = e from eq])
    · intro ex; exact ht'.1 (P.det ed (P.symm ex))
    · intro ex; exact nd (mem_insert.mpr (.inl (P.uniq ex hv)))
  · rintro ⟨t,d⟩ ht ⟨u,c⟩ hu eq
    simp only [Prod.mk.injEq] at eq
    have ed := ec t (mem_sigma.mp ht).1
    rw [eq.1] at ed
    have eu := ec u (mem_sigma.mp hu).1
    rw [P.det ed eu,eq.2]

private theorem enough (crit : G.Critical D) (f : Frame G P x y)
    (ht : t ≠ x) (a e : Fin D) :
    G.p D t - 2 ≤ (P.missing t \ {a,e}).card := by
  have m : G.p D t ≤ (P.missing t).card := by
    by_cases ty : t = y
    · subst t
      rw [missing_card_end f.B.empty ((f.deg y).le.trans (crit.cap y)),f.deg,Graph.p]
      omega
    rw [missing_card_other ht ty,f.deg,Graph.p]
  have u := card_sdiff_add_card_inter (P.missing t) ({a,e} : Finset (Fin D))
  have z : (P.missing t ∩ ({a,e} : Finset (Fin D))).card ≤ 2 :=
    (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans (by simp))
  omega

theorem weight_at (crit : G.Critical D) (f : Frame G P x y) (adj : P.adj x v)
    (e : Fin D) (b : V → ℝ) (M : ℝ) (pos : ∀ t, 0 ≤ b t)
    (ub : ∀ t, b t ≤ M) (cost : ∀ t, b t ≤ ((G.p D t - 2 : ℕ) : ℝ)) :
    ∑ t ∈ G.N v, b t ≤ (tests P x v e).card + (b x + M) := by
  obtain ⟨a,hv⟩ := adj
  let T := kept G P x v e
  let R := (G.N v).filter fun t => P.edge v t e
  have one : R.card ≤ 1 := card_le_one.mpr fun _ ht _ hu =>
    P.det (mem_filter.mp ht).2 (mem_filter.mp hu).2
  have cov : G.N v ⊆ (T ∪ {x}) ∪ R := by
    intro t ht
    by_cases edge : P.edge v t e
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,edge⟩)
    apply mem_union_left
    by_cases h : t = x
    · exact mem_union_right _ (mem_singleton.mpr h)
    exact mem_union_left _ (mem_filter.mpr ⟨ht,h,edge⟩)
  have st : ∑ t ∈ T, b t ≤ ((tests P x v e).card : ℝ) := by
    have c := Nat.cast_le (α := ℝ) |>.mpr (cover_tests f hv e)
    rw [Nat.cast_sum] at c
    refine le_trans (sum_le_sum ?_) c
    exact fun t ht => (cost _).trans (Nat.cast_le.mpr (enough crit f (mem_filter.mp ht).2.1 _ _))
  have sr : ∑ t ∈ R, b t ≤ M := by
    have u := sum_le_card_nsmul R b M (fun t _ => ub t)
    rw [nsmul_eq_mul] at u
    exact u.trans (mul_le_of_le_one_left ((pos x).trans (ub x)) (by exact_mod_cast one))
  have ov (A B : Finset V) : ∑ t ∈ A ∪ B, b t ≤ ∑ t ∈ A, b t + ∑ t ∈ B, b t := by
    have hh : (∑ t ∈ A ∪ B, b t) + ∑ t ∈ A ∩ B, b t = (∑ t ∈ A, b t) + ∑ t ∈ B, b t := sum_union_inter
    have lo : 0 ≤ ∑ t ∈ A ∩ B, b t := sum_nonneg fun _ _ => pos _
    linarith
  refine (sum_le_sum_of_subset_of_nonneg cov (fun t _ _ => pos t)).trans ?_
  rw [← add_assoc]
  refine (ov _ _).trans (add_le_add ((ov _ _).trans (add_le_add st ?_)) sr)
  simp


end
end V6.DCount
