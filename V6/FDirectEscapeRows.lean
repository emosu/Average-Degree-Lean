import V6.RetainDispatchSets
import V6.FDirectEscape

/-! Reindex the remaining triples by the four cases of the preparation
table, keeping the two mixed orders together. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z t : V}
    {a e g d i j c : Fin D} {A O F : Finset (Fin D)}

def allRows (A O : Finset (Fin D)) (u : Fin D → Fin D → ℝ) : ℝ :=
  (∑ g ∈ A, ∑ d ∈ A.erase g, u g d) +
  (∑ c ∈ O, ∑ i ∈ A, (u i c + u c i)) +
  (∑ g ∈ O, ∑ d ∈ O.erase g, u g d)

theorem allRows_eq (dis : Disjoint A O) (u : Fin D → Fin D → ℝ)
    (diag : ∀ i, u i i = 0) (supp : ∀ g d, g ∉ A ∪ O ∨ d ∉ A ∪ O → u g d = 0) :
    (∑ g, ∑ d, u g d) = allRows A O u := by
  have res : (∑ g, ∑ d, u g d) = ∑ g ∈ A ∪ O, ∑ d ∈ A ∪ O, u g d := by
    calc
      _ = ∑ g ∈ A ∪ O, ∑ d, u g d := by
        symm
        exact sum_subset (subset_univ _) fun g _ hg => sum_eq_zero fun d _ => supp g d (.inl hg)
      _ = _ := sum_congr rfl fun g _ => (sum_subset (subset_univ _) fun d _ hd =>
        supp g d (.inr hd)).symm
  have er (S : Finset (Fin D)) : (∑ g ∈ S, ∑ d ∈ S, u g d) =
      ∑ g ∈ S, ∑ d ∈ S.erase g, u g d := by
    apply sum_congr rfl
    intro g hg
    rw [← add_sum_erase S (u g) hg,diag,zero_add]
  rw [res]
  simp only [sum_union dis,sum_add_distrib,allRows]
  rw [er A,er O,sum_comm (s:=A) (t:=O) (f:=u)]
  ring

theorem triples_reindex (P : Color V D) (x y z : V) (F : Finset (Fin D)) (a e : Fin D) :
    ((Initial.triples P x y z F a e).card:ℝ) =
    allRows (choices P x F a e) (P.outside x e)
      (fun g d => ((targets P x y z F a e g d).card:ℝ)) := by
  let u := fun g d => ((targets P x y z F a e g d).card:ℝ)
  have ok {i : Fin D} (n : i ∉ protectedSet F a e) :
      i ∈ choices P x F a e ∪ P.outside x e := by
    by_cases h : i ∈ P.missing x
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,n⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mt mem_missing.mpr h,
      fun eq => n (mem_insert.mpr (.inl eq))⟩)
  have diag (i) : u i i = 0 := by
    have em : targets P x y z F a e i i = ∅ :=
      not_nonempty_iff_eq_empty.mp fun ⟨_,ht⟩ => labels_ne ht rfl
    simp [u,em]
  have supp (g d) (ne : g ∉ choices P x F a e ∪ P.outside x e ∨
      d ∉ choices P x F a e ∪ P.outside x e) : u g d = 0 := by
    have em : targets P x y z F a e g d = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨_,ht⟩
      obtain ⟨_,_,w⟩ := (mem_filter.mp ht).2
      exact ne.elim (fun h => h (ok w.gf)) (fun h => h (ok w.df))
    simp [u,em]
  have dis : Disjoint (choices P x F a e) (P.outside x e) :=
    disjoint_left.mpr fun _ hg ho => (mem_filter.mp ho).2.1 (mem_missing.mp (mem_sdiff.mp hg).1)
  rw [← allRows_eq dis u diag supp]
  let T := Initial.triples P x y z F a e
  have term (g d) : u g d = ∑ t, if (t,g,d) ∈ T then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have h : (univ.filter fun t => (t,g,d) ∈ T) = targets P x y z F a e g d := by
      ext t; simp only [mem_filter,mem_univ,true_and,mem_targets,T]
    rw [h]
  simp_rw [term]
  rw [show ((Initial.triples P x y z F a e).card:ℝ) =
      ∑ p : V × Fin D × Fin D, if p ∈ T then (1:ℝ) else 0 by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end
end V6.DCount.Dispatch
