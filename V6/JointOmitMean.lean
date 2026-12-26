import V6.JointOmitCount
import V6.LowSquareBase

/-! Average the injected successes and exceptional endpoint counts.
The sets E of possible directed edges need not depend on a coloring. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t v u : V} {d h e : Fin D} {E : Finset (V × V)}

theorem good_total (P : Color V D) (x y : V) (h : Fin D) (E : Finset (V × V)) :
    (∑ Q : Space P x y, ∑ r ∈ E, (good Q.val x y h r).card) ≤
      Fintype.card (Space P x y) * E.card := by
  rw [sum_comm]
  have b := sum_le_sum (s := E) fun r _ => good_count P x y h r
  rw [sum_const,smul_eq_mul,mul_comm] at b
  exact b

theorem exceptional_total (P : Color V D) (x y : V) (h : Fin D) (E : Finset (V × V)) :
    (∑ r ∈ E, (bad P x y h r).card) ≤ 4*D := by
  rw [bad_sum]
  have b := sum_le_sum (s := univ) fun i _ => bad_four P x y h i E
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at b
  exact b

theorem eta_total (b : Frame G P x y) (he : P.miss y h) (tx : ∀ r ∈ E, r.2 ≠ x) :
    (∑ r ∈ E, (bad P x y h r).card) ≤ G.deg x := by
  rw [bad_sum]
  have a := sum_le_sum (s := univ) fun d _ => bad_eta b.B he tx d
  rw [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at a
  exact a.trans (Row.Retain.outside_degree b h)

def omitted (G : Graph V) (P : Color V D) (E : Finset (V × V)) (h : Fin D) : ℝ :=
  ∑ r ∈ E, if P.edge r.1 r.2 h then (G.p D r.2:ℝ) else 0

theorem omitted_demand (b : Frame G P x y) (E : Finset (V × V)) (h : Fin D) :
    omitted G P E h ≤ ((∑ r ∈ E, (demand P h r).card:ℕ):ℝ) := by
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro r _
  split
  · rename_i edge
    have sub : univ.filter (P.adj r.2) ⊆ G.N r.2 :=
      fun _ hv => mem_N.mpr ((b.E _ _).mp (.inl (mem_filter.mp hv).2))
    rw [demand,if_pos edge,Graph.p,Graph.deg,missing_card]
    exact Nat.cast_le.mpr (Nat.sub_le_sub_left (card_le_card sub) _)
  · exact Nat.cast_nonneg _

theorem omitted_mean (b : Frame G P x y) (E : Finset (V × V)) (h : Fin D)
    (k : ℕ) (err : ∀ Q : Space P x y, (∑ r ∈ E, (bad Q.val x y h r).card) ≤ k) :
    mean (fun Q : Space P x y => omitted G Q.val E h) ≤ (E.card:ℝ) + k := by
  have bads := sum_le_sum (s := univ) fun Q _ => err Q
  rw [sum_const,card_univ,smul_eq_mul] at bads
  have all : (∑ Q : Space P x y, ∑ r ∈ E, (demand Q.val h r).card) ≤
      Fintype.card (Space P x y)*(E.card+k) := by
    simp_rw [fun (Q : Space P x y) (r : V × V) => split_demand Q.val x y h r,
      sum_add_distrib]
    rw [mul_add]
    exact Nat.add_le_add (good_total _ _ _ _ _) bads
  have n : (0:ℝ) < Fintype.card (Space P x y) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mean,div_le_iff₀ n,mul_comm]
  refine (sum_le_sum fun Q _ => omitted_demand (LowSquare.sample b Q) E h).trans ?_
  rw [← Nat.cast_sum]
  exact_mod_cast all

theorem omit_edges (b : Frame G P x y) (E : Finset (V × V)) (h : Fin D) :
    mean (fun Q : Space P x y => omitted G Q.val E h) ≤ (E.card:ℝ) + 4*D := by
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    omitted_mean b E h (4*D) (fun Q => exceptional_total Q.val x y h E)

theorem omit_edges_eta (b : Frame G P x y) (he : P.miss y h)
    (tx : ∀ r ∈ E, r.2 ≠ x) :
    mean (fun Q : Space P x y => omitted G Q.val E h) ≤ (E.card:ℝ) + G.deg x :=
  omitted_mean b E h (G.deg x)
    (fun Q => eta_total (LowSquare.sample b Q) ((Q.property.2.2 _).mpr he) tx)

end
end V6.Joint
