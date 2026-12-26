import V6.FailDrawSum

/-! Swapping the tuple sum with the ordered draw and the color index. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}

variable [Fintype V] {v : ℝ} {α : Type} {U : Finset α}
variable {f : Fin D → V → V × V → Fin D → Fin D → ℝ}

private theorem bind_one (A : Finset (Fin D)) (R : Fin D → V → Finset (V × V))
    (U : Finset α) (d : Fin D) (w : ℝ)
    (F : α → V → V × V → Fin D → Fin D → ℝ) :
    w * (∑ t, ∑ p ∈ R d t, avg A (fun i j => ∑ c ∈ U, F c t p i j)) =
      ∑ c ∈ U, avg A (fun i j => w * ∑ t, ∑ p ∈ R d t, F c t p i j) := by
  have u (t : V) (p : V × V) :
      avg A (fun i j => ∑ c ∈ U, F c t p i j) = ∑ c ∈ U, avg A (fun i j => F c t p i j) :=
    (avg_sum A U (fun c i j => F c t p i j)).symm
  simp_rw [u]
  have e (t) : (∑ p ∈ R d t, ∑ c ∈ U, avg A (fun i j => F c t p i j)) =
      ∑ c ∈ U, ∑ p ∈ R d t, avg A (fun i j => F c t p i j) := sum_comm
  simp_rw [e]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have q (t) := avg_sum A (R d t) (F c t)
  simp_rw [q]
  rw [avg_sum A univ (fun t i j => ∑ p ∈ R d t, F c t p i j),avg_smul]

theorem bind (hk : 2 ≤ A.card) (R : Fin D → V → Finset (V × V)) (v : ℝ) (U : Finset α)
    (F : Fin D → α → V → V × V → Fin D → Fin D → ℝ)
    (C E : Fin D → α → Fin D → Fin D → ℝ)
    (eq : ∀ d t p i j, f d t p i j = ∑ c ∈ U, F d c t p i j)
    (le : ∀ d, ∀ c ∈ U, ∀ i ∈ A, ∀ j ∈ A.erase i,
      (if d ∈ A then 1 else 1+v) * (∑ t, ∑ p ∈ R d t, F d c t p i j) ≤
        C d c i j + if d ∈ A then 0 else E d c i j) :
    rawBill A R v f ≤ (∑ d, ∑ c ∈ U, avg A (C d c)) +
      (∑ d ∈ Aᶜ, ∑ c ∈ U, avg A (E d c)) := by
  have er (d : Fin D) : (∑ c ∈ U, avg A (fun i j => if d ∈ A then 0 else E d c i j)) =
      if d ∉ A then ∑ c ∈ U, avg A (E d c) else 0 := by
    by_cases m : d ∈ A <;> simp [m,avg]
  have main (d : Fin D) :
      (if d ∈ A then 1 else 1+v) * (∑ t, ∑ p ∈ R d t, avg A (f d t p)) ≤
        (∑ c ∈ U, avg A (C d c)) + if d ∉ A then ∑ c ∈ U, avg A (E d c) else 0 := by
    have q : ∀ t p, f d t p = (fun i j => ∑ c ∈ U, F d c t p i j) :=
      fun t p => funext fun i => funext (eq d t p i)
    simp_rw [q]
    rw [bind_one,← er,← sum_add_distrib]
    refine sum_le_sum fun c hc => ?_
    rw [← avg_add]
    exact avg_mono hk (le d c hc)
  have h := sum_le_sum (s:=univ) fun d _ => main d
  rw [sum_add_distrib,← sum_filter] at h
  rw [show univ.filter (fun d => d ∉ A) = Aᶜ by ext; simp] at h
  exact h

end
end V6.FailDraw
