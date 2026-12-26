import V6.InitialRow
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {l : V → ℝ} {B : ℝ}

omit [Fintype V] in
theorem onepay (U : Finset V) (x : V) (l : V → ℝ) :
    (∑ t ∈ U, if t = x then l t else 0) = if x ∈ U then l x else 0 := by
  simp

set_option maxHeartbeats 800000
theorem row (f : Frame G P x y) (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ B)
    (z w : V) (a e : Fin D) (F : Finset (Fin D)) :
    (∑ t ∈ G.N w, l t) ≤ (∑ t ∈ cells G P x y z w a e F, l t) +
    (if w ∈ G.N x then l x else 0) + l z + F.card * B + (if w=x then 3*B else 0) := by
  let U := G.N w
  let C := cells G P x y z w a e F
  let X (t : V) := if t = x then l t else 0
  let Z (t : V) := if t = z then l t else 0
  let A (t : V) := if t ∈ painted P w F then l t else 0
  let E (t : V) := if t = y then l t else 0
  let R (t : V) := if t ∈ painted P w {a,e} then l t else 0
  let W (t : V) := if w=x then E t + R t else 0
  let J (t : V) := if t ∈ C then l t else 0
  have zJ (t) : 0 ≤ J t := by unfold J; split; exact pos t; exact le_rfl
  have zX (t) : 0 ≤ X t := by unfold X; split; exact pos t; exact le_rfl
  have zZ (t) : 0 ≤ Z t := by unfold Z; split; exact pos t; exact le_rfl
  have zA (t) : 0 ≤ A t := by unfold A; split; exact pos t; exact le_rfl
  have zE (t) : 0 ≤ E t := by unfold E; split; exact pos t; exact le_rfl
  have zR (t) : 0 ≤ R t := by unfold R; split; exact pos t; exact le_rfl
  have zW (t) : 0 ≤ W t := by unfold W; split; exact add_nonneg (zE _) (zR _); exact le_rfl
  have pt (t) (ht : t ∈ U) : l t ≤ J t + X t + Z t + A t + W t := by
    have p := zJ t
    have q := zX t
    have r := zZ t
    have s := zA t
    have u := zW t
    by_cases tx : t=x
    · rw [show X t = l t from if_pos tx]; linarith
    by_cases tz : t=z
    · rw [show Z t = l t from if_pos tz]; linarith
    by_cases bl : w=x ∧ t=y
    · rw [show W t = E t + R t from if_pos bl.1, show E t = l t from if_pos bl.2]
      linarith [zR t]
    obtain ⟨g,hg⟩ := ((f.E w t).mpr (mem_N.mp ht)).resolve_right
      (fun k => k.elim bl (fun j => tx j.1))
    by_cases gf : g ∈ F
    · have a₁ : t ∈ painted P w F := mem_filter.mpr ⟨mem_univ _,g,gf,hg⟩
      rw [show A t = l t from if_pos a₁]; linarith
    by_cases sp : w=x ∧ g ∈ ({a,e} : Finset (Fin D))
    · have a₁ : t ∈ painted P w {a,e} := mem_filter.mpr ⟨mem_univ _,g,sp.2,hg⟩
      rw [show W t = E t + R t from if_pos sp.1, show R t = l t from if_pos a₁]
      linarith [zE t]
    have tc : t ∈ C := mem_filter.mpr ⟨ht,tx,tz,g,hg,gf,fun wx =>
      ⟨fun ty => bl ⟨wx,ty⟩,fun ga => sp ⟨wx,by simp [ga]⟩, fun ge => sp ⟨wx,by simp [ge]⟩⟩⟩
    rw [show J t = l t from if_pos tc]; linarith
  have h₀ := sum_le_sum pt
  simp only [sum_add_distrib] at h₀
  have cj : ∑ t ∈ U, J t = ∑ t ∈ C, l t := by
    unfold J
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (show C ⊆ U from filter_subset _ _)]
  have cx : (∑ t ∈ U, X t) = if w ∈ G.N x then l x else 0 := by
    unfold X U
    rw [onepay]
    exact if_congr (by rw [mem_N,mem_N]; exact ⟨G.symm,G.symm⟩) rfl rfl
  have cz : ∑ t ∈ U, Z t ≤ l z := by
    unfold Z; rw [onepay]; split; exact le_rfl; exact pos _
  have cw : ∑ t ∈ U, W t ≤ if w=x then 3*B else 0 := by
    unfold W
    by_cases wx : w=x
    · simp only [if_pos wx, sum_add_distrib]
      have ec : ∑ t ∈ U, E t ≤ B := by
        unfold E; rw [onepay]; split; exact ub _; exact (pos x).trans (ub x)
      have cc : (({a,e} : Finset (Fin D)).card:ℝ) ≤ 2 := by
        exact_mod_cast (show ({a,e} : Finset (Fin D)).card ≤ 2 from (card_insert_le _ _).trans (by simp))
      have rc : ∑ t ∈ U, R t ≤ 2 * B := (paint_pay pos ub P w {a,e} U).trans
        (mul_le_mul_of_nonneg_right cc ((pos x).trans (ub x)))
      linarith
    simp [wx]
  rw [cj,cx] at h₀
  exact h₀.trans (add_le_add (add_le_add (add_le_add le_rfl cz) (paint_pay pos ub P w F U)) cw)

end
end V6.DCount.Initial
