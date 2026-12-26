import V6.FanUniform

/-! Average degree and the two target statements. The definitions of
the targets do not assert their truth. Only the degree range explicitly
indicated in the theorems below is established here. -/
namespace V6.Graph
open Finset
noncomputable section
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ}

def avg (G : Graph V) : ℝ := (∑ x, (G.deg x : ℝ)) / Fintype.card V

def LocalBound (G : Graph V) (D : ℕ) : Prop :=
  ∀ U : Finset V, U.Nonempty → 2 * ∑ x ∈ U, G.p D x < 23 * (G.ball2 U).card

def UniformTarget : Prop :=
  ∀ (V : Type) [Fintype V] (G : Graph V) (D : ℕ), G.Critical D → G.LocalBound D

def LargeTarget : Prop :=
  ∃ D₀ : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V) (D : ℕ),
    D₀ ≤ D → G.Critical D → (D : ℝ) - 5 < G.avg

theorem Critical.deficiency (h : G.Critical D) :
    (∑ x, G.p D x) + (∑ x, G.deg x) = Fintype.card V * D := by
  rw [← sum_add_distrib]
  have eq (x) : G.p D x + G.deg x = D := Nat.sub_add_cancel (h.cap x)
  simp [eq,smul_eq_mul]
  
theorem Critical.average_iff (h : G.Critical D) (c : ℝ) :
    (D:ℝ)-c < G.avg ↔ ((∑ x, G.p D x : ℕ):ℝ) < c * Fintype.card V := by
  obtain ⟨v,_⟩ := h.attained
  haveI : Nonempty V := ⟨v⟩
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hh := congrArg (fun a : ℕ => (a:ℝ)) h.deficiency
  dsimp only at hh
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at hh
  unfold avg
  rw [lt_div_iff₀ hn,Nat.cast_sum]
  constructor <;> intro g <;> linarith

theorem Critical.established_range (h : G.Critical D) (hD : D ≤ 35) :
    G.LocalBound D ∧ (D : ℝ) - 23/2 < G.avg := by
  refine ⟨fun _ hU => h.uniform_35 hD hU,?_⟩
  obtain ⟨v,_⟩ := h.attained
  have H := h.uniform_ball1_35 hD (show (univ : Finset V).Nonempty from ⟨v,mem_univ _⟩)
  have hu : G.ball1 univ = univ := by simp [ball1]
  rw [hu,card_univ] at H
  rw [h.average_iff]
  have b : (2:ℝ) * ((∑ x, G.p D x : ℕ):ℝ) < 23 * (Fintype.card V:ℝ) := by exact_mod_cast H
  linarith

end
end V6.Graph
