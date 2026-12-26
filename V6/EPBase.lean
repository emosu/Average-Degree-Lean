import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Common endpoint-class accounting for Lemmas 4.1 and 4.2.
An array n records one fixed outside color in one coloring. -/
namespace V6.EP
open Finset
noncomputable section
variable {V : Type} [Fintype V] {k j o m : ℕ} {n : V → ℕ}

def big (k j : ℕ) (n : V → ℕ) : Finset V :=
  univ.filter (fun t => k-1-j ≤ n t)

def mixed (k j : ℕ) (n : V → ℕ) : ℕ :=
  (k - ∑ t, n t) + (∑ t ∈ big k j n, if n t = k-1-j then j+1 else k) +
    ∑ t ∈ big k j n, (k-n t)

def raw (k j o m : ℕ) (n : V → ℕ) : ℕ :=
  min m (o-1) * (∑ t, n t) + (o-1)*((k - ∑ t, n t) + ∑ t ∈ big k j n, (k-n t))

def p0 (o m : ℕ) : ℝ := (↑(min m (o-1) : ℕ) : ℝ) / ↑(o-1 : ℕ)
def nu (k : ℕ) : ℕ := k/(k-9)
def Dk (k : ℕ) : ℝ := 1 + (nu k:ℝ)*max (18-(k:ℝ)) 0/k
def theta (k : ℕ) : ℝ := (nu k:ℝ)*min 9 ((k:ℝ)-9)/k
def tau (k : ℕ) : ℝ := if k = 4 then 1 else 2/(k:ℝ)

def epcount (k j : ℕ) (n : V → ℕ) (p : ℝ) : ℝ :=
  1 + (∑ t ∈ big k j n, ((k:ℝ)-(2-p)*(n t:ℝ))) / k

theorem n_le (hn : ∑ t,n t ≤ k) (t : V) : n t ≤ k :=
  (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ t)).trans hn

theorem n_sum (j : ℕ) (k : ℕ) (n : V → ℕ) : (∑ t ∈ big k j n, n t) ≤ ∑ t, n t :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem big_card (hk : j+3 ≤ k) (hn : ∑ t,n t ≤ k) :
    (big k j n).card ≤ k / (k-1-j) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < k-1-j)).mpr
  have z : (∑ _t ∈ big k j n, (k-1-j)) ≤ ∑ t ∈ big k j n, n t :=
    by
      apply sum_le_sum
      intro t ht
      exact (mem_filter.mp ht).2
  rw [sum_const,smul_eq_mul] at z
  exact z.trans ((n_sum j k n).trans hn)

theorem big_short (hk : 4 ≤ k) (hn : ∑ t,n t ≤ k) :
    (big k 1 n).card ≤ if k = 4 then 2 else 1 := by
  have z := big_card (show 1+3 ≤ k from hk) hn
  by_cases eq : k = 4
  · simpa [eq] using z
  rw [if_neg eq]
  exact z.trans (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < k-1-1)).mpr
    (by omega)))

theorem big_single {z : V} (hk : 4 ≤ k) (hn : ∑ t,n t ≤ k) (hz : k-1 ≤ n z) :
    big k 1 n = {z} := by
  classical
  ext t
  rw [big,mem_filter,mem_singleton]
  constructor
  · intro ht
    by_contra ne
    have l : n t+n z ≤ k := by
      have sub : ({t,z} : Finset V) ⊆ univ := subset_univ _
      have s := (sum_le_sum_of_subset_of_nonneg sub (f := n)
        (fun _ _ _ => Nat.zero_le _)).trans hn
      simpa only [sum_insert (show t ∉ ({z} : Finset V) by simp [ne]),sum_singleton] using s
    have := ht.2
    omega
  · rintro rfl
    exact ⟨mem_univ _,by omega⟩

theorem mixed_card (hk : j+3 ≤ k) (hn : ∑ t,n t ≤ k) :
    mixed k j n ≤ k+2*j*(big k j n).card := by
  have l : (∑ t ∈ big k j n, ((if n t = k-1-j then j+1 else k) + (k-n t))) ≤
      ∑ t ∈ big k j n, (n t + 2*j) := by
    apply sum_le_sum
    intro t ht
    have b : k-1-j ≤ n t := (mem_filter.mp ht).2
    split <;> omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    Nat.mul_comm (big k j n).card] at l
  have := n_sum j k n
  unfold mixed
  omega

theorem mixed_long (hk : 13 ≤ k) (hn : ∑ t,n t ≤ k) :
    mixed k 8 n ≤ k + 16 * (k/(k-9)) := by
  have h : 8 + 3 ≤ k := by omega
  have z := big_card h hn
  rw [Nat.sub_sub] at z
  exact (mixed_card h hn).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 z) _)

theorem mixed_short (hk : 4 ≤ k) (hn : ∑ t,n t ≤ k) :
    mixed k 1 n ≤ k + (if k = 4 then 4 else 2) := by
  have z := big_short hk hn
  have a := mixed_card (show 1+3 ≤ k from hk) hn
  split <;> split at z <;> omega

end
end V6.EP
