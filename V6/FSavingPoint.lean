import V6.FSavingBase

/-! A color with n or more paths to the same member of S contributes a
full unit to the scaled pair mass. All other terminals together account
for at most two entries in that color. -/
namespace V6.DCount.Saving
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D k n j : ℕ} {P : Color V D} {x t : V}
    {e c : Fin D} {S : Finset V}

def R (P : Color V D) (x : V) (e : Fin D) (S : Finset V) (n : ℕ) :=
  (P.outside x e).filter fun c => ∃ z ∈ S, n ≤ N P x c z

def B (P : Color V D) (x : V) (e : Fin D) (k : ℕ) :=
  (∑ c ∈ P.outside x e, ∑ t, pair k (N P x c t)) / D

theorem unique_class (size : (P.missing x).card = k) (hj : j=1 ∨ j=2)
    (eq : k=n+j) (hc : c ∈ R P x e S n) (t : V) :
    N P x c t ≤ 2 ∨ n ≤ N P x c t := by
  obtain ⟨z,_,hz⟩ := (mem_filter.mp hc).2
  by_cases a : t=z
  · exact .inr (a.symm ▸ hz)
  have sub : ({t,z} : Finset V) ⊆ univ := subset_univ _
  have bound := (sum_le_sum_of_subset_of_nonneg sub (f := N P x c)
    (fun _ _ _ => Nat.zero_le _)).trans (N_sum_le P x c)
  rw [sum_insert (show t ∉ ({z} : Finset V) by simp [a]),sum_singleton,size] at bound
  exact .inl (by omega)

theorem unit_pair (hk : 11 ≤ k) (hn : 11 ≤ n) (hc : c ∈ R P x e S n) :
    1 ≤ omega k n * (∑ t, pair k (N P x c t)) := by
  obtain ⟨z,_,hz⟩ := (mem_filter.mp hc).2
  have le := single_le_sum (f := fun t => pair k (N P x c t))
    (fun _ _ => pair_nonneg hk _) (mem_univ z)
  exact (at_least_one hk hn hz).trans (mul_le_mul_of_nonneg_left le (omega_pos hk hn).le)

theorem R_bound (hk : 11 ≤ k) (hn : 11 ≤ n) (P : Color V D)
    (x : V) (e : Fin D) (S : Finset V) :
    ((R P x e S n).card:ℝ) ≤ omega k n *
      (∑ c ∈ R P x e S n, ∑ t, pair k (N P x c t)) := by
  have v := sum_le_sum (s := R P x e S n) fun _ hc => unit_pair hk hn hc
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at v
  exact v

theorem B_ge (hk : 11 ≤ k) (hn : 11 ≤ n) (P : Color V D)
    (x : V) (e : Fin D) (S : Finset V) :
    ((R P x e S n).card:ℝ)/D ≤ omega k n * B P x e k := by
  unfold B
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((R_bound hk hn P x e S).trans ?_) (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (omega_pos hk hn).le
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  exact fun _ _ _ => sum_nonneg (fun _ _ => pair_nonneg hk _)

theorem B_lower (_size : (P.missing x).card = k) (_hj : j=1 ∨ j=2)
    (eq : k=n+j) (hn : 11 ≤ n) (e : Fin D) (S : Finset V) :
    ((R P x e S n).card:ℝ)/D/omega k n ≤ B P x e k := by
  have hk : 11 ≤ k := by omega
  rw [div_le_iff₀ (omega_pos hk hn),mul_comm]
  exact B_ge hk hn P x e S

end
end V6.DCount.Saving
