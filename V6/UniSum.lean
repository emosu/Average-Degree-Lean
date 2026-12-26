import V6.UniBase
namespace V6.Uni
open Color Graph Graph.Chain Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z t w : V}

theorem in_ball {z : V} (hz : z ∈ U) : z ∈ G.ball2 U :=
  mem_union_left _ (mem_union_left _ hz)

theorem square_cost (h : G.Critical D) (hd : 36 ≤ D) (U : Finset V) :
    (∑ z, (Y G U z)^2) + (∑ z, (W G D U z)^2) ≤
    (∑ x ∈ U, Uniform.Bu (G.p D x)) + 23/2 * ((G.ball2 U).card:ℝ)
      - ∑ x ∈ U, (G.p D x:ℝ) := by
  let b (z) := if z ∈ U then Uniform.Bu (G.p D z) else 0
  let c (z) := if z ∈ G.ball2 U then (23/2:ℝ) else 0
  let p (z) := if z ∈ U then (G.p D z:ℝ) else 0
  have pt (z) : (Y G U z)^2 + (W G D U z)^2 ≤ b z + c z - p z := by
    by_cases hz : z ∈ U
    · have hz' : z ∈ G.ball2 U := in_ball hz
      simp only [Y,W,b,c,p,if_pos hz,if_pos hz',Uniform.Bu]; linarith
    by_cases hz' : z ∈ G.ball2 U
    · have ne := (h.lemma_4_4 hd).1
      unfold Uniform.Bu at ne
      simp only [Y,W,b,c,p,if_neg hz,if_pos hz']
      push_cast at ne
      linarith
    simp [Y,W,b,c,p,hz,hz']
  have sg := sum_le_sum (s := univ) fun z _ => pt z
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib] at sg
  unfold b c p at sg
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at sg
  rw [mul_comm (23/2:ℝ)]
  exact sg

theorem of_square (h : G.Critical D) (hd : 36 ≤ D) {U : Finset V}
    (goal : (∑ x ∈ U, Uniform.Bu (G.p D x)) <
      (∑ z, (Y G U z)^2) + (∑ z, (W G D U z)^2)) :
    2 * ∑ x ∈ U, G.p D x < 23 * (G.ball2 U).card := by
  have a := goal.trans_le (square_cost h hd U)
  have b : (2:ℝ) * (∑ x ∈ U, (G.p D x:ℝ)) < 23 * ((G.ball2 U).card:ℝ) := by linarith
  exact_mod_cast b


end
end V6.Uni
