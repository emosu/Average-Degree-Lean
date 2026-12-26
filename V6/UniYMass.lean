import V6.UniYBase

/-! A deterministic mass carried by a sublist of neighbors. -/
namespace V6.Uni.YProof
open Color Graph Graph.Chain Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z v : V}

def mass (D : ℕ) (u : V → ℝ) (C : Finset V) (x v : V) : ℝ :=
  if v ∈ C then u x/(D:ℝ) else 0

omit [Fintype V] in
theorem mass_nn {u : V → ℝ} (p : 0 ≤ u x) (C : Finset V) (D : ℕ) (v : V) :
    0 ≤ mass D u C x v := by
  unfold mass
  split
  · exact div_nonneg p (Nat.cast_nonneg _)
  exact le_rfl

theorem collect (G : Graph V) (D : ℕ) (U : Finset V) (u : V → ℝ)
    (zero : ∀ x ∉ U, u x = 0) (v : V) :
    (∑ x ∈ U, mass D u (G.N x) x v) = T G D u v := by
  have ext : (∑ x ∈ U, mass D u (G.N x) x v) = ∑ x, mass D u (G.N x) x v :=
    sum_subset (subset_univ _) fun x _ hx => by simp [mass,zero x hx]
  have eq : univ.filter (fun x => v ∈ G.N x) = G.N v := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_N]
    exact ⟨fun h => G.symm h,fun h => G.symm h⟩
  rw [ext,T]
  simp only [mass,← sum_filter,eq,← sum_div]

theorem collect_b (G : Graph V) (D : ℕ) (U : Finset V) (v : V) :
    (∑ x ∈ U, mass D (b G D U) (G.N x) x v) = T G D (b G D U) v :=
  collect G D U _ (fun _ h => if_neg h) v

theorem collect_L (hd : 36 ≤ D) (C : V → Finset V)
    (sub : ∀ x ∈ U, C x ⊆ G.N x) (v : V) :
    (∑ x ∈ U, mass D (L G D U) (C x) x v) ≤ T G D (L G D U) v := by
  rw [← collect G D U (L G D U) (fun _ h => if_neg h) v]
  apply sum_le_sum
  intro x hx
  by_cases hv : v ∈ C x
  · simp only [mass,if_pos hv,if_pos (sub x hx hv),le_refl]
  rw [mass,if_neg hv]
  exact mass_nn (L_nn hd G U x) _ _ _

def short (G : Graph V) (D : ℕ) (U : Finset V) (x v : V) :=
  mass D (b G D U) (G.N x) x v * (2*(11/40)*Y G U v - (11/40)^2*T G D (b G D U) v)

def long (G : Graph V) (D : ℕ) (U : Finset V) (C : Finset V) (x v : V) :=
  mass D (L G D U) C x v * (2*mu G D x*(Y G U v - (11/40)*T G D (weight G D U x) v))

def flow (G : Graph V) (D : ℕ) (U : Finset V) (C : V → Finset V) (v : V) :=
  (11/40)*T G D (b G D U) v + ∑ x ∈ U, mu G D x * mass D (L G D U) (C x) x v

theorem point (hd : 36 ≤ D) (C : V → Finset V) (sub : ∀ x ∈ U, C x ⊆ G.N x)
    (v : V) :
    (∑ x ∈ U, (short G D U x v + long G D U (C x) x v)) ≤
      2 * Y G U v * flow G D U C v - flow G D U C v ^ 2 := by
  let M := fun x => mass D (L G D U) (C x) x v
  let B := T G D (b G D U) v
  let A := T G D (L G D U) v
  let H := Y G U v
  have sq := weightedM U (mu G D) M A
    (fun x _ => mass_nn (L_nn hd G U x) _ _ _) (collect_L hd C sub v)
  have eq (x : V) : long G D U (C x) x v =
      2*(H-(11/40)*B)*(mu G D x*M x) - A*(mu G D x^2*M x) := by
    unfold long
    rw [T_w]
    unfold H B A M mu
    ring
  rw [sum_add_distrib]
  simp_rw [eq]
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  unfold short
  rw [← sum_mul,collect_b]
  unfold flow
  change B*(2*(11/40)*H-(11/40)^2*B) +
    (2*(H-(11/40)*B)*(∑ x ∈ U, mu G D x*M x) - A*(∑ x ∈ U, mu G D x^2*M x)) ≤
    2*H*((11/40)*B+∑ x ∈ U, mu G D x*M x) - ((11/40)*B+∑ x ∈ U, mu G D x*M x)^2
  linarith only [sq]

end
end V6.Uni.YProof
