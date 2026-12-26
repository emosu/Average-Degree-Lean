import V6.FiveMarks
import V6.ForcedMean
import V6.Mixed
import Mathlib.Tactic.Positivity

/-! The random mark distribution used in Section 3.3. The input coloring
fixes both missing sets. The means range over all colorings with these sets. -/
namespace V6.LowSquare
open Color Graph Graph.Chain Loss Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z t : V} {T : Finset V} {π : V → V → Color V D}

def prob (P : Color V D) (x y z : V) : ℝ :=
  mean fun Q : Space P x y => if z ∈ Q.val.marks x y then 1 else 0

def count (G : Graph V) (P : Color V D) (x y t : V) : ℝ :=
  mean fun Q : Space P x y => ∑ z ∈ Q.val.marks x y, ((G.N z ∩ G.N t).card : ℝ)

def column (G : Graph V) (π : V → V → Color V D) (x z : V) : ℝ :=
  ∑ y ∈ G.N x, prob (π x y) x y z

def f (G : Graph V) (D : ℕ) (x : V) : ℝ := ((D - G.deg x + 1 : ℕ) : ℝ)
def g (G : Graph V) (D : ℕ) (x : V) : ℝ :=
  (1 - 3 * ((G.deg x : ℝ) / D)) / (1 - (G.deg x : ℝ) / D)

def K₀ (G : Graph V) (T : Finset V) (π : V → V → Color V D) (c : ℝ) (z : V) : ℝ :=
  c * ∑ x ∈ T, g G D x / (G.deg x : ℝ) * column G π x z

def Realizes (G : Graph V) (T : Finset V) (π : V → V → Color V D) :=
  ∀ x ∈ T, ∀ y ∈ G.N x, Frame G (π x y) x y

def share (Ω : V → ℝ) (x t : V) := Ω t ^ 2 / (Ω x ^ 2 + Ω t ^ 2)
def F (G : Graph V) (D : ℕ) (Ω : V → ℝ) (x t : V) :=
  (G.deg x : ℝ) / G.deg t * g G D t * share Ω x t

theorem realize (h : G.Critical D) (T : Finset V) :
    ∃ π : V → V → Color V D, Realizes G T π := by
  have ht (x y : V) : ∃ P : Color V D, G.adj x y → Frame G P x y := by
    by_cases e : G.adj x y
    · obtain ⟨Q,b,a,_⟩ := h.blank e
      exact ⟨Q, fun _ => ⟨b,a⟩⟩
    obtain ⟨v,ev⟩ := h.neighbor x
    obtain ⟨Q,_⟩ := h.blank ev
    exact ⟨Q,fun a => (e a).elim⟩
  exact ⟨fun x y => (ht x y).choose,
    fun x _ y hy => (ht x y).choose_spec (mem_N.mp hy)⟩

omit [Fintype V] in
theorem sample (b : Frame G P x y) (Q : Space P x y) : Frame G Q.val x y :=
  ⟨b.B.transfer Q.property.1,fun u v => by rw [← b.E,aug,aug,Q.property.1]⟩

theorem marks_size (h : G.Critical D) (b : Frame G P x y) (Q : Space P x y) :
    ((Q.val.marks x y).card : ℝ) = f G D x := by
  have qb := sample b Q
  rw [marks_card qb.B,missing_card_start qb.B.empty ((qb.deg x).le.trans (h.cap x)),qb.deg]
  rfl

theorem weighted (P : Color V D) (x y : V) (a : V → ℝ) :
    ∑ z, prob P x y z * a z =
      mean (fun Q : Space P x y => ∑ z ∈ Q.val.marks x y, a z) := by
  have one (Q : Space P x y) :
      (∑ z ∈ Q.val.marks x y, a z) =
      ∑ z : V, (if z ∈ Q.val.marks x y then (1:ℝ) else 0) * a z := by
    simp only [ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter]
  simp_rw [one]
  rw [mean_finsum univ (fun Q : Space P x y => fun z =>
    (if z ∈ Q.val.marks x y then (1:ℝ) else 0) * a z)]
  apply sum_congr rfl
  intro z _
  unfold prob mean
  rw [← sum_mul,div_mul_eq_mul_div]

theorem mass (h : G.Critical D) (b : Frame G P x y) : ∑ z, prob P x y z = f G D x := by
  have hp : (0:ℝ) < Fintype.card (Space P x y) := by exact_mod_cast Fintype.card_pos
  have eq := weighted P x y (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul,marks_size h b] at eq
  rw [eq,mean,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

theorem column_mass (h : G.Critical D) (p : Realizes G T π) (hx : x ∈ T) :
    ∑ z, column G π x z = (G.deg x : ℝ) * f G D x := by
  unfold column
  rw [sum_comm]
  rw [sum_congr rfl (show ∀ y ∈ G.N x, (∑ z, prob (π x y) x y z) = f G D x from
    fun y hy => mass h (p x hx y hy))]
  rw [sum_const,nsmul_eq_mul]
  rfl

theorem prob_nonneg (P : Color V D) (x y z : V) : 0 ≤ prob P x y z := by
  unfold prob mean
  exact div_nonneg (sum_nonneg fun i _ => by split <;> norm_num) (Nat.cast_nonneg _)

theorem prob_le (b : Frame G P x y) (z : V) :
    prob P x y z ≤ if y ∈ G.N z then 1 else 0 := by
  apply mean_le_const
  intro Q
  split
  · rename_i hz
    obtain ⟨i,_,e⟩ := (mem_filter.mp hz).2
    rw [if_pos (mem_N.mpr (G.symm ((sample b Q).edge e)))]
  · split <;> norm_num

theorem column_le (p : Realizes G T π) (ht : t ∈ T) (z : V) :
    column G π t z ≤ ((G.N z ∩ G.N t).card : ℝ) := by
  have hh := sum_le_sum (s := G.N t) fun y hy => prob_le (p t ht y hy) z
  rw [sum_ite_mem,sum_const,nsmul_eq_mul,mul_one,inter_comm] at hh
  exact hh

theorem count_eq (G : Graph V) (P : Color V D) (x y t : V) :
    count G P x y t = ∑ z, prob P x y z * ((G.N z ∩ G.N t).card : ℝ) :=
  (weighted P x y (fun z => ((G.N z ∩ G.N t).card : ℝ))).symm

theorem count_le (h : G.Critical D) (b : Frame G P x y) (t : V) :
    count G P x y t ≤ (G.deg t : ℝ) * f G D x := by
  rw [count_eq]
  calc
    _ ≤ ∑ z, prob P x y z * (G.deg t : ℝ) := by
      apply sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (prob_nonneg _ _ _ _)
      exact Nat.cast_le.mpr (card_le_card inter_subset_right)
    _ = _ := by rw [← sum_mul,mass h b,mul_comm]

theorem overlap (p : Realizes G T π) (ht : t ∈ T) (x : V) :
    ∑ z, column G π x z * column G π t z ≤ ∑ y ∈ G.N x, count G (π x y) x y t := by
  simp_rw [show ∀ z, column G π x z = ∑ y ∈ G.N x, prob (π x y) x y z from fun _ => rfl,
    sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [count_eq]
  exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (column_le p ht z) (prob_nonneg _ _ _ _)

end
end V6.LowSquare
