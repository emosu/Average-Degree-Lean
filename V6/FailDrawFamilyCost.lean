import V6.FailDrawFamily
import V6.FailCoverHit

/-! Cost of the remaining labels on picked paths. A protected first
edge color accounts for at most two selected paths. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial FailDraw
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {L : V → ℝ} {α ε : ℝ}
  {R : Finset (Fin D)} {p : V × V}
namespace Data
variable (q : Data G P x y e false R l)


theorem extra_count (ε : ℝ) :
    FailWalk.testCount (q.extraTests ε) =
      ∑ z ∈ q.S, ∑ p ∈ q.paths z, ((q.extraLabels ε z p.1 p.2).card:ℝ) := by
  let price (d : Fin D) (t : V) (p : V × V) :=
    if p.1 ∈ q.S ∧ (p.2,t) ∈ q.paths p.1 ∧ d ∈ q.extraLabels ε p.1 p.2 t then (1:ℝ) else 0
  have eq (d t) : ((q.extraTests ε d t).card:ℝ) = ∑ p, price d t p := by
    unfold price extraTests
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have price_eq (t : V) (p : V × V) :
      (∑ d, price d t p) = if p.1 ∈ q.S then
        (if (p.2,t) ∈ q.paths p.1 then ((q.extraLabels ε p.1 p.2 t).card:ℝ) else 0)
        else 0 := by
    by_cases hz : p.1 ∈ q.S
    · by_cases hp : (p.2,t) ∈ q.paths p.1
      · simp [price,hz,hp]
      simp [price,hp]
    simp [price,hz]
  have swap (t) : (∑ d, ∑ p, price d t p) = ∑ p, ∑ d, price d t p := sum_comm
  unfold FailWalk.testCount
  simp_rw [eq]
  rw [sum_comm]
  simp_rw [swap,price_eq]
  rw [sum_comm,Fintype.sum_prod_type]
  have full {α : Type} [DecidableEq α] (s : Finset α) [Fintype α] (a : α → ℝ) :
      (∑ v ∈ s, a v) = ∑ v, if v ∈ s then a v else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [full q.S]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ q.S
  · simp only [hz,if_true]
    rw [full (q.paths z),Fintype.sum_prod_type]
  simp [hz]

theorem extra_cost (ep : 0 < ε) (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (hz : z ∈ q.S) (hp : p ∈ q.paths z) :
    L p.2 ≤ ((q.extraLabels ε z p.1 p.2).card:ℝ) +
      (if ∃ β ∈ q.omitSet z, P.edge z p.1 β then (D:ℝ) else 0) + (ε*D+4) := by
  have le := (cap p.2).trans (Nat.cast_le.mpr (Nat.sub_le _ 1))
  have r : 0 ≤ ε*D+4 := by positivity
  by_cases miss : edgeLabel P z p.1 e ∈ q.omitSet z
  · rw [if_pos ⟨_,miss,(q.path_info hp).2.2.2.1⟩]
    exact le.trans ((Nat.cast_le.mpr (by unfold Graph.p; omega : G.p D p.2 ≤ D)).trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right r)))
  have b : (0:ℝ) ≤ (if ∃ β ∈ q.omitSet z, P.edge z p.1 β then (D:ℝ) else 0) :=
    ite_nonneg (Nat.cast_nonneg _) le_rfl
  by_cases ht : ε*D ≤ (G.p D p.2:ℝ)
  · rw [extraLabels,if_pos ⟨miss,ht⟩]
    have bound : (q.omitSet z).card ≤ 3 := by simpa using q.omit_size hz
    have h : G.p D p.2 ≤ (P.missing p.2 \ insert (edgeLabel P z p.1 e) (q.omitSet z)).card + 4 := by
      have h1 := Joint.deficit q.frame p.2
      have h2 := card_insert_le (edgeLabel P z p.1 e) (q.omitSet z)
      have h3 := le_card_sdiff (insert (edgeLabel P z p.1 e) (q.omitSet z)) (P.missing p.2)
      omega
    refine le.trans ((Nat.cast_le.mpr h).trans ?_)
    push_cast
    linarith only [b,mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) D)]
  exact (le.trans (le_of_not_ge ht)).trans ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 4)).trans
    (le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) b)))

theorem extra_paid (h : G.Critical D) (ep : 0 < ε)
    (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ)) :
    q.pickedCost L ≤ FailWalk.testCount (q.extraTests ε) + (2*ε*(D:ℝ)^3 + 14*(D:ℝ)^2) := by
  have s := sum_le_sum fun z hz => sum_le_sum fun p hp => q.extra_cost ep cap (z:=z) (p:=p) hz hp
  simp only [sum_add_distrib] at s
  have eq : q.pickedCost L = ∑ z ∈ q.S, ∑ p ∈ q.paths z, L p.2 :=
    sum_congr rfl fun z _ => (q.path_sum z (fun _ t => L t)).symm
  rw [eq,q.extra_count]
  refine s.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have per (z) (hz : z ∈ q.S) :
      (∑ p ∈ q.paths z, if ∃ β ∈ q.omitSet z, P.edge z p.1 β then (D:ℝ) else 0) ≤
      3*(2*(D:ℝ)) :=
    (q.selected_spokes z _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show (q.omitSet z).card ≤ 3 by simpa using q.omit_size hz)) (by positivity))
  have a := sum_le_sum per
  rw [sum_const,nsmul_eq_mul] at a
  have sz : (q.S.card:ℝ) ≤ D := Nat.cast_le.mpr (q.card h)
  have b := a.trans (mul_le_mul_of_nonneg_right sz (by positivity))
  have ht (z : V) : (∑ _p ∈ q.paths z, (ε*D+4)) ≤ 2*D*(ε*D+4) := by
    rw [q.path_sum z (fun _ _ => ε*D+4)]
    refine le_trans ?_ (show (G.deg z:ℝ)*(2*(ε*D+4)) ≤ 2*D*(ε*D+4) from
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap z)) (by positivity)).trans_eq (by ring))
    rw [Graph.deg,← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun w _ => ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      ((q.picked_inj z w).trans (q.picks_size z w))) (by positivity)
  have c := sum_le_sum (s:=q.S) fun z _ => ht z
  rw [sum_const,nsmul_eq_mul] at c
  simp only [sum_add_distrib] at c
  refine (add_le_add b (c.trans (mul_le_mul_of_nonneg_right sz (by positivity)))).trans_eq ?_
  ring

end Data
end
end V6.FailCover
