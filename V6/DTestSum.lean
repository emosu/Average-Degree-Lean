import V6.DWeight
import V6.DOuter
import V6.DFan
import V6.DMix

namespace V6.DCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}


def mixedFee (P : Color V D) (x y : V) (e : Fin D) (j : ℕ) :=
  ∑ c ∈ P.outside x e, ∑ i ∈ P.missing x,
    ((mixed P x y j i c).card + (mixed P x y j c i).card)

private theorem inside_no (h : P.Blank x y) (tr : Trial P x v g d)
    (mv : Can P x y v j {g,d}) (ig : g ∈ P.missing x) (id : d ∈ P.missing x) : False := by
  obtain ⟨t,tx,eg,md⟩ := tr
  obtain ⟨adj,K,sep,_,step⟩ := mv
  exact fan_stop h adj step (Row.Off.identity P x _) sep tx eg ig md id (by simp) (by simp)

def dirFee (P : Color V D) (x y v : V) (e : Fin D) (j : ℕ) : ℕ :=
  ∑ c ∈ P.outside x e, ∑ i ∈ P.missing x,
    ((if v ∈ mixed P x y j i c then 1 else 0) + (if v ∈ mixed P x y j c i then 1 else 0))

theorem tests_four (h : P.Blank x y) (e : Fin D) (j : ℕ) (v : V) :
    (tests P x v e).card ≤
      (except2 P x y v e j).card + (outer P x y v e j).card + dirFee P x y v e j := by
  let A := P.missing x
  let O := P.outside x e
  let L := (A ×ˢ O).filter fun p => v ∈ mixed P x y j p.1 p.2
  let R := (O ×ˢ A).filter fun p => v ∈ mixed P x y j p.1 p.2
  have sub : tests P x v e ⊆ (except2 P x y v e j ∪ outer P x y v e j) ∪ (L ∪ R) := by
    rintro ⟨g,d⟩ hm
    obtain ⟨el,tr⟩ := (mem_filter.mp hm).2
    change Eligible P x v e g d at el
    change Trial P x v g d at tr
    by_cases can : Can P x y v j {g,d}
    · have tab : v ∈ mixed P x y j g d := mem_filter.mpr ⟨mem_univ _,tr,can⟩
      by_cases ig : g ∈ A
      · have od : d ∈ O := mem_filter.mpr ⟨mem_univ _,
          fun md => inside_no h tr can ig (mem_missing.mpr md),el.2.2.1⟩
        exact mem_union_right _ (mem_union_left _
          (mem_filter.mpr ⟨mem_product.mpr ⟨ig,od⟩,tab⟩))
      have og : g ∈ O := mem_filter.mpr ⟨mem_univ _,fun mg => ig (mem_missing.mpr mg),el.2.1⟩
      by_cases id : d ∈ A
      · exact mem_union_right _ (mem_union_right _
          (mem_filter.mpr ⟨mem_product.mpr ⟨og,id⟩,tab⟩))
      have od : d ∈ O := mem_filter.mpr ⟨mem_univ _,fun md => id (mem_missing.mpr md),el.2.2.1⟩
      exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨mem_product.mpr ⟨og,od⟩,el.1,tr,can,el⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,el,can⟩))
  have d : L.card + R.card = dirFee P x y v e j := by
    unfold L R dirFee
    rw [card_filter,card_filter,sum_product,sum_product,sum_comm (s := A)]
    simp only [sum_add_distrib,A,O]
  rw [← d]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))

theorem dirFee_sum (P : Color V D) (x y : V) (e : Fin D) (j : ℕ) (W : Finset V) :
    ∑ v ∈ W, dirFee P x y v e j ≤ mixedFee P x y e j := by
  unfold dirFee mixedFee
  rw [sum_comm]
  apply sum_le_sum
  intro c _
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_add_distrib,← card_filter,← card_filter]
  exact Nat.add_le_add (card_le_card fun _ h => (mem_filter.mp h).2)
    (card_le_card fun _ h => (mem_filter.mp h).2)

theorem weight_sum (crit : G.Critical D) (f : Frame G P x y)
    (W : Finset V) (adj : ∀ v ∈ W, P.adj x v)
    (except : ∀ v ∈ W, (except2 P x y v e j).card ≤ 2)
    (b : V → ℝ) (M : ℝ) (pos : ∀ t, 0 ≤ b t)
    (ub : ∀ t, b t ≤ M) (cost : ∀ t, b t ≤ ((G.p D t - 2 : ℕ) : ℝ)) :
    ∑ v ∈ W, ∑ t ∈ G.N v, b t ≤
      W.card * (2 + b x + M) + (mixedFee P x y e j : ℝ) +
      ((∑ v ∈ W, (outer P x y v e j).card : ℕ) : ℝ) := by
  have one (v) (hv : v ∈ W) : ∑ t ∈ G.N v, b t ≤
      (2 + b x + M) + (dirFee P x y v e j : ℝ) + (outer P x y v e j).card := by
    have l := weight_at crit f (adj v hv) e b M pos ub cost
    have u := Nat.cast_le (α := ℝ) |>.mpr (tests_four f.B e j v)
    have z := Nat.cast_le (α := ℝ) |>.mpr (except v hv)
    simp only [Nat.cast_add,Nat.cast_ofNat] at u z
    linarith only [l,u,z]
  have r := sum_le_sum one
  have m := Nat.cast_le (α := ℝ) |>.mpr (dirFee_sum P x y e j W)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_sum] at r
  exact r.trans (add_le_add (add_le_add le_rfl m) le_rfl)


end
end V6.DCount
