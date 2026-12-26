import V6.AsPartition
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint FailWalk DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n k N M : ℕ} {P : Color V D} {G : Graph V}
    {x y v t : V} {e : Fin D} {A I : Finset (Fin D)} {ε : ℝ}
variable {fixed : Bool}
def setZ (P : Color V D) (x y : V) (e : Fin D) (fixed : Bool) (I : Finset (Fin D)) (l : ℕ)
    (q : Space P x y) := q.val.failures x y e fixed (P.missing x) I l

def freq (P : Color V D) (x y : V) (e : Fin D) (fixed : Bool) (I : Finset (Fin D)) (l : ℕ)
    (t : V) := mean (fun q => if t ∈ setZ P x y e fixed I l q then 1 else 0)

def rate (P : Color V D) (x y : V) (e : Fin D) (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) :=
  mean (fun Q : Space P x y => spot D (candidates Q.val x y e fixed I l))

def correction (P : Color V D) (x : V) (fixed : Bool) : ℝ :=
  ((if fixed then (P.missing x).card else 0:ℕ):ℝ)/D


theorem freq_bounds (P : Color V D) (x y : V) (e : Fin D) (b : Bool) (I : Finset (Fin D))
    (l : ℕ) (t : V) : 0 ≤ freq P x y e b I l t ∧ freq P x y e b I l t ≤ 1 := by
  unfold freq
  exact ⟨div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _),
    mean_le_const fun _ => by split <;> norm_num⟩

theorem freq_sum (f : Frame G P x y) (e : Fin D) (fixed : Bool) (I : Finset (Fin D)) (l : ℕ)
    (wt : V → ℝ) :
    T G D (fun t => freq P x y e fixed I l t * wt t) y =
      mean (fun q => ∑ z ∈ setZ P x y e fixed I l q, wt z) / D := by
  unfold T
  congr 1
  have fn (q : Space P x y) : (∑ z ∈ setZ P x y e fixed I l q, wt z) =
      ∑ z ∈ G.N y, (if z ∈ setZ P x y e fixed I l q then 1 else 0:ℝ) * wt z := by
    simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter]
    rw [inter_eq_right.mpr (show setZ P x y e fixed I l q ⊆ G.N y from z_sub (LowSquare.sample f q) e _ _ _ _)]
  simp_rw [fn]
  rw [mean_finsum (G.N y) (fun q z => (if z ∈ setZ P x y e fixed I l q then 1 else 0:ℝ)*wt z)]
  refine sum_congr rfl fun t _ => ?_
  unfold freq mean
  rw [← sum_mul,div_mul_eq_mul_div]

theorem freq_total (f : Frame G P x y) (e : Fin D) (fixed : Bool) (I : Finset (Fin D))
    (l : ℕ) : T G D (freq P x y e fixed I l) y + rate P x y e fixed I l +
      correction P x fixed = 1 := by
  have d : 0 < (D:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt e.isLt)
  have h := freq_sum f e fixed I l (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  rw [h]
  unfold rate spot correction
  rw [FailWalk.mean_div,← add_div,← add_div,div_eq_iff d.ne',one_mul]
  have pos : (Fintype.card (Space P x y):ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have t (q : Space P x y) :
      ((setZ P x y e fixed I l q).card:ℝ) + (candidates q.val x y e fixed I l).card +
      ((if fixed then (P.missing x).card else 0:ℕ):ℝ) = D := by
    have k := size_partition (f.B.transfer q.property.1) e I l fixed
    unfold candidates at k ⊢
    rw [space_A] at k ⊢
    unfold setZ
    rw [add_comm _ ((q.val.destSet _ _ _).card:ℝ)]
    exact_mod_cast k
  have u := sum_congr (s₁:=univ) rfl (fun q _ => t q)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at u
  unfold mean
  rw [← add_div,div_add' _ _ _ pos]
  exact (div_eq_iff pos).mpr (by linarith only [u])

end
end V6.Asym