import V6.FailOmitTail
import V6.JointAbsences
import V6.JointDropBase
import V6.ShortAvg

/-! The directed walks and the charge for deleting one color. Large terminals
are controlled by all the endpoint counts. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}

def walks (G : Graph V) (u : V) : Finset (V × V) :=
  univ.filter fun p => G.adj u p.1 ∧ G.adj p.1 p.2

def big (G : Graph V) (D : ℕ) (u : V) : Finset (V × V) :=
  (walks G u).filter fun p => (log D)^2 < (G.p D p.2:ℝ)

def one (G : Graph V) (P : Color V D) (u : V) (i : Fin D) : ℝ :=
  ∑ w ∈ G.N u, ∑ t ∈ G.N w, if P.edge w t i then (G.p D t:ℝ) else 0

def charge (G : Graph V) (P : Color V D) (S : Finset V) (F : V → Finset (Fin D)) : ℝ :=
  ∑ u ∈ S, ∑ w ∈ G.N u, ∑ t ∈ G.N w,
    if ∃ i ∈ F u, P.edge w t i then (G.p D t:ℝ) else 0

theorem walks_sum (G : Graph V) (u : V) (a : V → V → ℝ) :
    (∑ p ∈ walks G u, a p.1 p.2) = ∑ w ∈ G.N u, ∑ t ∈ G.N w, a w t := by
  rw [walks,sum_filter,Fintype.sum_prod_type]
  simp only [Graph.N,sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases ad : G.adj u w <;> simp [ad]

theorem big_sources (h : G.Critical D) (u : V) :
    ((big G D u).image Prod.fst).card ≤ D := by
  refine le_trans (card_le_card ?_) (h.cap u)
  intro w hw
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
  exact mem_N.mpr (mem_filter.mp (mem_filter.mp hp).1).2.1

theorem log_sq_one (hd : 64 ≤ D) : 1 < (log D)^2 := by
  have hp : (64:ℝ) ≤ D := by exact_mod_cast hd
  have lb := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at lb
  have hd' : (2:ℝ)^6 ≤ D := by linarith
  have le := log_le_log (by norm_num) hd'
  rw [log_pow] at le
  norm_num at le lb
  have gt : 1 < log D := by linarith
  nlinarith

theorem big_cap (hd : 64 ≤ D) (L : V → ℝ) (lp : ∀ t, 0 ≤ L t)
    (lg : ∀ t, (log D)^2 < (G.p D t:ℝ) → (log D)^2-1 ≤ L t) (u : V) :
    ((big G D u).card:ℝ) ≤ (D:ℝ)^2/((log D)^2-1) * DCount.T2 G D L u := by
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have le : ((big G D u).card:ℝ)*((log D)^2-1) ≤ ∑ w ∈ G.N u, ∑ t ∈ G.N w, L t := by
    rw [← walks_sum G u (fun _ t => L t),← nsmul_eq_mul,← sum_const]
    apply le_trans (b := ∑ p ∈ big G D u, L p.2)
    · exact sum_le_sum fun p hp => lg p.2 (mem_filter.mp hp).2
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => lp p.2)
  rw [DCount.T2,div_mul_div_comm,mul_comm ((log D)^2-1),mul_div_mul_left _
    _ (pow_ne_zero 2 dp.ne')]
  exact (le_div_iff₀ (sub_pos.mpr (log_sq_one hd))).mpr le

theorem Y_sum (f : Frame G P x y) (E : Finset (V × V)) (i : Fin D) :
    (∑ p ∈ E, if P.edge p.1 p.2 i then (G.p D p.2:ℝ) else 0) ≤
      ∑ j, Y P E i j := by
  have rep (j) : Y P E i j = ∑ p ∈ E, if P.edge p.1 p.2 i ∧ P.miss p.2 j then (1:ℝ) else 0 := by
    rw [Y_pairs,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [rep]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  by_cases ev : P.edge p.1 p.2 i
  · simp only [ev,if_true,true_and]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (Joint.deficit f p.2)
  · simp [ev]

theorem Y_inverse (P : Color V D) (E : Finset (V × V)) (i : Fin D) :
    (∑ j, Y P E j i) ≤ E.card := by
  have rep (j) : Y P E j i = ∑ p ∈ E, if P.edge p.1 p.2 j ∧ P.miss p.2 i then (1:ℝ) else 0 := by
    rw [Y_pairs,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [rep]
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ E, (1:ℝ)) ?_ (by simp)
  apply sum_le_sum
  intro p _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (show (univ.filter fun j => P.edge p.1 p.2 j ∧ P.miss p.2 i).card ≤ 1 from
    card_le_one.mpr fun _ a _ b => P.uniq (mem_filter.mp a).2.1 (mem_filter.mp b).2.1)

theorem large_bound (f : Frame G P x y) (Q : Space P x y) (ok : Q ∉ outliers P x y E)
    (i : Fin D) :
    (∑ p ∈ E, if Q.val.edge p.1 p.2 i then (G.p D p.2:ℝ) else 0) ≤
      (E.card:ℝ) + D*(D:ℝ)^(2/3:ℝ) := by
  refine (Y_sum (LowSquare.sample f Q) E i).trans ?_
  have adj (j : Fin D) : Y Q.val E i j ≤ Y Q.val E j i + (D:ℝ)^(2/3:ℝ) := by
    have a := le_of_not_gt (show ¬ (D:ℝ)^(2/3:ℝ) < |Y Q.val E i j - Y Q.val E j i|
      from fun h => ok (mem_filter.mpr ⟨mem_univ _,i,j,h⟩))
    linarith only [(abs_le.mp a).2]
  have hh := sum_le_sum (s := univ) fun j _ => adj j
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  exact hh.trans (add_le_add (Y_inverse Q.val E i) le_rfl)

end
end V6.FailOmit
