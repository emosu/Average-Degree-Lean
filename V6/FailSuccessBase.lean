import V6.FailDrawSuccess
import V6.FailCoverCommonFour

/-! The mass of usable successes at a single selected edge averages the
two free entries before substituting the prescribed entries of the draw.
Avoidance is stated for the actual colors after substitution. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l : ℕ} {P : Color V D} {x y z w t : V}
  {a e β g d i j : Fin D} {A W B : Finset (Fin D)} {p : V × V}
  {U : Fin D → Fin D → Fin D → Prop} {ε : ℝ}

def successes (A : Finset (Fin D)) (g : Fin D) (U : Fin D → Fin D → Fin D → Prop) : ℝ :=
  ∑ d, avg A (fun i j => if U d (left A g d i) (right A g d i j) then 1 else 0)

def Accepts (P : Color V D) (x : V) (a e : Fin D) (W : Finset (Fin D))
    (p : V × V) (d i : Fin D) : Prop :=
  d ≠ i ∧ d ∉ insert e (insert a W) ∧ i ∉ insert e (insert a W) ∧
    P.miss p.2 d ∧ (d ∉ P.missing x → (P.sweep x i d).miss p.2 i)

theorem Restored.first_missing
    (s : Restored P x y z w t a e β g d (left (P.missing x) g d i)
      (right (P.missing x) g d i j) W l)
    (go : d ∉ P.missing x) : (P.sweep x i d).miss t i := by
  have fresh : i ∈ P.missing x := by
    rw [← outside_first go g i j]
    exact s.draw.first_inside
  refine (off_path ?_).2.mpr s.miss
  intro link
  have loss : FirstLoss P x t g d (left (P.missing x) g d i)
      (right (P.missing x) g d i j) := by
    rw [FirstLoss,outside_first go]
    exact ⟨go,record_of (mem_missing.mp fresh) (fun m => go (mem_missing.mpr m))
      s.term.xt.symm link s.miss⟩
  exact s.safe (.inl loss)

theorem Restored.accepts
    (s : Restored P x y z w t a e β g d (left (P.missing x) g d i)
      (right (P.missing x) g d i j) W l)
    (ne : d ≠ i) (free : i ∉ insert e (insert a W)) :
    Accepts P x a e W (w,t) d i := by
  have de : d ∉ insert e (insert a W) := by
    simpa [excluded] using s.df
  exact ⟨ne,de,free,s.miss,s.first_missing⟩

theorem avoid_loss (A : Finset (Fin D)) (g : Fin D) (U : Fin D → Fin D → Fin D → Prop)
    (hk : 2 ≤ A.card) (B : Finset (Fin D)) (gf : g ∉ B)
    (no : ∀ d i j, U d i j → ¬ Disjoint ({d,i,j}:Finset (Fin D)) B) :
    successes A g U ≤ (B.card:ℝ)+D*(2*B.card/(A.card:ℝ)) := by
  have point (d i j : Fin D) :
      (if U d (left A g d i) (right A g d i j) then (1:ℝ) else 0) ≤
        bar B d + (bar B i + bar B j) := by
    have pos (u) : 0 ≤ bar B u := ite_nonneg zero_le_one le_rfl
    split
    · next m =>
        by_cases df : d ∈ B
        · exact (le_of_eq (show 1 = bar B d from (if_pos df).symm)).trans
            (le_add_of_nonneg_right (add_nonneg (pos i) (pos j)))
        by_cases fi : i ∈ B
        · exact (le_of_eq (show 1 = bar B i from (if_pos fi).symm)).trans
            ((le_add_of_nonneg_right (pos j)).trans (le_add_of_nonneg_left (pos d)))
        by_cases fj : j ∈ B
        · exact (le_of_eq (show 1 = bar B j from (if_pos fj).symm)).trans
            ((le_add_of_nonneg_left (pos i)).trans (le_add_of_nonneg_left (pos d)))
        exact (no _ _ _ m (disjoint_insert_left.mpr ⟨df,avoids gf df fi fj A⟩)).elim
    · exact add_nonneg (pos d) (add_nonneg (pos i) (pos j))
  have per (d : Fin D) :
      avg A (fun i j => if U d (left A g d i) (right A g d i j) then 1 else 0) ≤
      bar B d + 2*B.card/(A.card:ℝ) := by
    refine le_trans (avg_mono hk (fun i _ j _ => point d i j)) ?_
    rw [avg_add A (fun _ _ => bar B d) (fun i j => bar B i + bar B j),avg_const hk]
    exact add_le_add le_rfl (avg_bar hk B)
  have total := sum_le_sum (s := univ) fun d _ => per d
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at total
  simpa only [bar,sum_boole,filter_mem_eq_inter,univ_inter] using total

theorem success_avoid (A : Finset (Fin D)) (g : Fin D) (U : Fin D → Fin D → Fin D → Prop)
    (hk : 2 ≤ A.card) (hkε : 271 ≤ ε*A.card) (many : ε*D ≤ successes A g U)
    (sz : B.card ≤ 90) (gf : g ∉ B) :
    ∃ d i j, U d i j ∧ Disjoint ({d,i,j}:Finset (Fin D)) B := by
  by_contra! no
  have cnt := many.trans (avoid_loss A g U hk B gf no)
  have kp : (0:ℝ) < A.card := Nat.cast_pos.mpr (by omega)
  have kd : (A.card:ℝ) ≤ D := Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin D))
  have sz' : (B.card:ℝ) ≤ 90 := by exact_mod_cast sz
  have m := mul_le_mul_of_nonneg_right cnt kp.le
  rw [add_mul,mul_assoc (D:ℝ),div_mul_cancel₀ _ kp.ne'] at m
  have p := mul_le_mul_of_nonneg_right hkε (Nat.cast_nonneg (α := ℝ) D)
  have q := mul_le_mul_of_nonneg_right sz' (Nat.cast_nonneg (α := ℝ) D)
  have u := mul_le_mul_of_nonneg_left kd (Nat.cast_nonneg (α := ℝ) B.card)
  linarith only [m,p,q,u,kp,kd]

end
end V6.FailDraw
