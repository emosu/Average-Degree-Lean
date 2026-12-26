import V6.FailCoverBase

/-! Convert the concrete test index to the sum of row label counts,
without multiplicity for possible openings and moves. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

namespace Data
variable (q : Data G P x y e fixed R l)

def ntests (z w : V) := ∑ t ∈ q.ends z w, ((q.labels z w t).card:ℝ)

theorem count_charged :
    FailWalk.testCount q.charged = ∑ z ∈ q.S, ∑ w ∈ G.N z, q.ntests z w := by
  let cost (d : Fin D) (t : V) (p : V × V) := if p.1 ∈ q.S ∧ p.2 ∈ G.N p.1 ∧
    t ∈ q.ends p.1 p.2 ∧ d ∈ q.labels p.1 p.2 t then (1:ℝ) else 0
  have h1 (d t) : ((q.charged d t).card:ℝ) = ∑ p, cost d t p := by
    unfold cost charged
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h2 (p : V × V) (t) : (∑ d, cost d t p) =
      if p.1 ∈ q.S ∧ p.2 ∈ G.N p.1 ∧ t ∈ q.ends p.1 p.2
      then ((q.labels p.1 p.2 t).card:ℝ) else 0 := by
    unfold cost
    by_cases hz : p.1 ∈ q.S
    · by_cases hw : p.2 ∈ G.N p.1
      · by_cases ht : t ∈ q.ends p.1 p.2
        · simp only [hz,hw,ht,true_and,if_true]
          rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
        simp [ht]
      simp [hw]
    simp [hz]
  have h3 (t) : (∑ d, ∑ p, cost d t p) = ∑ p, ∑ d, cost d t p := sum_comm
  have h4 (s : Finset V) (a : V → ℝ) :
      (∑ v ∈ s, a v) = ∑ v, if v ∈ s then a v else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  unfold FailWalk.testCount
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [h3,h2]
  rw [sum_comm,Fintype.sum_prod_type,h4 q.S]
  refine sum_congr rfl fun z _ => ?_
  rw [h4 (G.N z)]
  by_cases hz : z ∈ q.S
  · simp only [hz,true_and,if_true]
    apply sum_congr rfl
    intro w _
    by_cases hw : w ∈ G.N z
    · simp only [hw,true_and,if_true]
      exact (h4 _ _).symm
    simp [hw]
  simp [hz]

theorem full (f : Frame G P x y) (he : P.miss y e) (hi : R ⊆ P.missing x)
    (all : fixed = false → R = P.missing x) (hs : fixed = true → 11 ≤ R.card) (l : ℕ) :
    ∃ q : Data G P x y e fixed R l, q.S = q.Z ∧
      q.Z = P.failures x y e fixed (P.missing x) R (l+1) := by
  obtain ⟨W,fail,wit⟩ := level_fails f.B rfl hi all he (l+1)
  exact ⟨⟨_,_,W,f,fail,Subset.refl _,wit,hs⟩,rfl,rfl⟩

theorem marks (f : Frame G P x y) (he : P.miss y e) (l : ℕ) :
    ∃ q : Data G P x y e false (P.missing x) l, q.S = P.marks x y ∧
      q.Z = P.failures x y e false (P.missing x) (P.missing x) (l+1) := by
  obtain ⟨q,_,eq⟩ := full f he (Subset.refl _) (fun _ => rfl)
    (fixed := false) (by simp) l
  have sub : P.marks x y ⊆ q.Z := by rw [eq]; exact marks_subset_failures _ _ _ _ _ _ _
  exact ⟨{ q with S := P.marks x y, sub := sub },rfl,eq⟩

end Data
end
end V6.FailCover
