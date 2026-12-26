import V6.Lemma65
import V6.Parameters

/-! Root weights, the loads for the failure estimates and the three
terms in the endpoint square of Theorem 2. -/
namespace V6.Asym
open Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x t : V}


def roots (G : Graph V) (D : ℕ) : Finset V :=
  univ.filter fun x => 13 ≤ G.p D x

@[simp] theorem mem_roots : x ∈ roots G D ↔ 13 ≤ G.p D x := by simp [roots]

def w (G : Graph V) (D M : ℕ) (x : V) :=
  Weights.choose M (G.p D x) ((G.deg x:ℝ)/D)
def v (G : Graph V) (D M : ℕ) (x : V) := (w G D M x).v
def j (G : Graph V) (D M : ℕ) (x : V) := (w G D M x).j
def mu (G : Graph V) (D M : ℕ) (x : V) := (w G D M x).μ
def ell (G : Graph V) (D : ℕ) (x : V) := Weights.ell D (G.p D x)
def R (G : Graph V) (D : ℕ) (x : V) := Weights.R (G.p D x)

def a (G : Graph V) (D M : ℕ) (x t : V) :=
  max (j G D M t/v G D M x) (1 - (max (v G D M t/v G D M x - 1) 0)^2)
def load (G : Graph V) (D M : ℕ) (x t : V) :=
  a G D M x t * ell G D t + R G D t
def alpha (G : Graph V) (D M : ℕ) (x : V) : ℝ :=
  if G.p D x ≤ M then 1/6 else 2/3
def Q (G : Graph V) (D : ℕ) (t : V) := (11/40)*T2 G D (R G D) t
def P' (G : Graph V) (D M : ℕ) (H : V → V → ℝ) (t : V) :=
  ∑ x ∈ roots G D, v G D M x * H x t
def E (G : Graph V) (D M : ℕ) (U : V → V → ℝ) (t : V) :=
  ∑ x ∈ roots G D, j G D M x * U x t
def Jx (G : Graph V) (D : ℕ) (x : V) :=
  T2 G D (fun t => if t=x then ell G D t else 0)

theorem valid (h : G.Critical D) (hx : x ∈ roots G D) (M : ℕ) :
    Weights.Valid M (G.p D x) ((G.deg x:ℝ)/D) := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  exact Weights.valid _ _ _ (mem_roots.mp hx) (by positivity)
    ((div_le_one dp).mpr (Nat.cast_le.mpr (h.cap x)))

theorem ranges (h : G.Critical D) (hx : x ∈ roots G D) (M : ℕ) :
    Weights.vf ≤ v G D M x ∧ v G D M x ≤ 2 ∧ 0 < j G D M x ∧ j G D M x ≤ Weights.vf ∧
    2/5 ≤ mu G D M x ∧ mu G D M x ≤ 1 := by
  obtain ⟨a,b,c,d,e,f,_⟩ := valid h hx M
  exact ⟨a,b,c,d,e,f⟩

theorem v_pos (h : G.Critical D) (hx : x ∈ roots G D) (M : ℕ) : 0 < v G D M x :=
  lt_of_lt_of_le (by norm_num [Weights.vf]) (ranges h hx M).1

theorem a_bounds (h : G.Critical D) (hx : x ∈ roots G D) (ht : t ∈ roots G D) (M : ℕ) :
    0 ≤ a G D M x t ∧ a G D M x t ≤ 1 ∧ j G D M t ≤ v G D M x * a G D M x t := by
  have vp := v_pos h hx M
  have tj := (ranges h ht M).2.2
  exact ⟨(div_nonneg tj.1.le vp.le).trans (le_max_left _ _),
    max_le ((div_le_one vp).mpr (tj.2.1.trans (ranges h hx M).1))
      (sub_le_self _ (sq_nonneg _)),
    (div_le_iff₀' vp).mp (le_max_left _ _)⟩

end
end V6.Asym
