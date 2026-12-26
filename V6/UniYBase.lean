import V6.UniBase

/-! Weights and normalized neighbor sums for the intermediate vertices. -/
namespace V6.Uni.YProof
open Color Graph Graph.Chain Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z v : V}

def T (G : Graph V) (D : ℕ) (w : V → ℝ) (v : V) := (∑ t ∈ G.N v, w t)/(D:ℝ)

def lam (G : Graph V) (D : ℕ) (x : V) := Uniform.lam (G.p D x) (s G D x)
def mu (G : Graph V) (D : ℕ) (x : V) := 2*(11/40)*lam G D x
def weight (G : Graph V) (D : ℕ) (U : Finset V) (x t : V) :=
  b G D U t + lam G D x * L G D U t

theorem lam_range (G : Graph V) (D : ℕ) (x : V) :
    0 ≤ lam G D x ∧ lam G D x ≤ 1 := by
  unfold lam Uniform.lam
  split_ifs <;> norm_num

theorem w_formula (hd : 36 ≤ D) (G : Graph V) (U : Finset V) (x t : V) :
    weight G D U x t =
      Uniform.weight D (lam G D x) (if t ∈ U then G.p D t else 0) := by
  by_cases h : t ∈ U
  · simp [weight,Uniform.weight,b,L,h]
  have e : Uniform.ell D 0 = 0 := le_antisymm
    (by simpa using (Initial.ell_bounds hd 0).2.2) (Initial.ell_bounds hd _).1
  simp [weight,Uniform.weight,b,L,h,e,Uniform.bWeight]

theorem b_range (G : Graph V) (D : ℕ) (U : Finset V) (t : V) :
    0 ≤ b G D U t ∧ b G D U t ≤ 9 ∧ b G D U t ≤ ((G.p D t-2 : ℕ):ℝ) := by
  unfold b
  split
  · unfold Uniform.bWeight
    refine ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _,
      (min_le_left _ _).trans (max_le ?_ (Nat.cast_nonneg _))⟩
    by_cases h : 2 ≤ G.p D t
    · rw [Nat.cast_sub h,Nat.cast_ofNat]
    have p : (G.p D t:ℝ) ≤ 2 := by exact_mod_cast (show G.p D t ≤ 2 by omega)
    exact (sub_nonpos.mpr p).trans (Nat.cast_nonneg _)
  exact ⟨le_rfl,by norm_num,Nat.cast_nonneg _⟩

theorem L_nn (hd : 36 ≤ D) (G : Graph V) (U : Finset V) (t : V) :
    0 ≤ L G D U t := by
  unfold L
  split
  · exact (Initial.ell_bounds hd _).1
  exact le_rfl

theorem w_range (hd : 36 ≤ D) (G : Graph V) (U : Finset V) (x t : V) :
    0 ≤ weight G D U x t ∧ weight G D U x t ≤ ((G.p D t-2 : ℕ):ℝ) := by
  obtain ⟨pb,ub,cb⟩ := b_range G D U t
  obtain ⟨pl,ul⟩ := lam_range G D x
  have pn := L_nn hd G U t
  refine ⟨add_nonneg pb (mul_nonneg pl pn),?_⟩
  have el : L G D U t ≤ ((G.p D t-11:ℕ):ℝ) := by
    unfold L
    split
    · exact (Initial.ell_bounds hd _).2.2
    exact Nat.cast_nonneg _
  have cost := (mul_le_of_le_one_left pn ul).trans el
  by_cases h : 11 ≤ G.p D t
  · rw [Nat.cast_sub h,Nat.cast_ofNat] at cost
    rw [Nat.cast_sub (show 2 ≤ G.p D t by omega),Nat.cast_ofNat,weight]
    linarith only [ub,cost]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero] at cost
  unfold weight
  linarith only [cb,cost]

theorem Y_at (hx : x ∈ U) (hv : v ∈ G.N x) : Y G U v = 7/4 := by
  have h : v ∈ G.ball2 U :=
    mem_union_left _ (mem_union_right U (mem_biUnion.mpr ⟨x,hx,hv⟩))
  exact if_pos h

theorem T_w (G : Graph V) (D : ℕ) (U : Finset V) (x v : V) :
    T G D (weight G D U x) v =
      T G D (b G D U) v + lam G D x*T G D (L G D U) v := by
  simp only [T,weight,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

theorem average_attain {A : Type} (S : Finset A) (f : A → ℝ) (ne : S.Nonempty) :
    ∃ a ∈ S, (∑ i ∈ S, f i)/(S.card:ℝ) ≤ f a := by
  obtain ⟨a,ha,mx⟩ := exists_max_image S f ne
  have p : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have w := sum_le_sum (s:=S) mx
  rw [sum_const,nsmul_eq_mul,mul_comm] at w
  exact ⟨a,ha,(div_le_iff₀ p).mpr w⟩

end
end V6.Uni.YProof
