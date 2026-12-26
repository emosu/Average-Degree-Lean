import V6.FDirectEscapeRows

/-! The four table rows, including losses in the two sweeps afterwards.
The escape correction keeps the denominators for one and two bans
separate until the mixed estimates are added. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z t : V}
    {a e g d i j c : Fin D} {A O F : Finset (Fin D)}

def lateCost (P : Color V D) (x z : V) (e : Fin D) (A O : Finset (Fin D)) : ℝ :=
  (∑ g ∈ A, ∑ d ∈ A.erase g, ((lateSet P x z e g d g d).card:ℝ)) +
  (∑ c ∈ O, ∑ i ∈ A,
    ((∑ j ∈ A.erase i, ((lateSet P x z e i c i j).card:ℝ)) / ((A.card:ℝ)-3) +
      (∑ j ∈ A.erase i, ((lateSet P x z e c i i j).card:ℝ)) / ((A.card:ℝ)-1))) +
  (∑ g ∈ O, ∑ d ∈ O.erase g,
    (∑ i ∈ A, ∑ j ∈ A.erase i, ((lateSet P x z e g d i j).card:ℝ)) /
      ((A.card:ℝ)*(A.card-1)))

private theorem mix_rewrite (P : Color V D) (x : V) (A : Finset (Fin D)) (c : Fin D) :
    (∑ i ∈ A, ((∑ j ∈ A.erase i, ((Direct.bad P x i c j {i,j}).card:ℝ)) / ((A.card:ℝ)-1) +
      (∑ j ∈ A.erase i, ((Direct.bad P x c i i {i,j}).card:ℝ)) / ((A.card:ℝ)-1))) =
    (Direct.mix P x A c:ℝ) / ((A.card:ℝ)-1) := by
  simp only [Direct.mix,Nat.cast_sum,Nat.cast_add,sum_add_distrib,← sum_div,add_div]

private theorem escape_two (O : Finset (Fin D)) (b : ℝ) :
    (∑ g ∈ O, ∑ _d ∈ O.erase g, b) = b*(O.card:ℝ)*(O.card-1) := by
  calc
    _ = ∑ _g ∈ O, ((O.card:ℝ)-1)*b := by
      refine sum_congr rfl fun g hg => ?_
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hg,
        Nat.cast_sub (card_pos.mpr ⟨g,hg⟩ : 1 ≤ O.card),Nat.cast_one]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem allRows_bound (sub : A ⊆ P.missing x) (hn : 11 ≤ n)
    (u : Fin D → Fin D → ℝ)
    (ii : ∀ g ∈ A, ∀ d ∈ A, u g d ≤ ((lateSet P x z e g d g d).card:ℝ))
    (io : ∀ g ∈ A, ∀ d ∈ O, u g d ≤
      (∑ i ∈ A.erase g, ((Direct.bad P x g d i {g,i}).card:ℝ)) / ((A.card:ℝ)-1) +
      (6*T1 n/((n:ℝ)-1) + 2/((n:ℝ)-3)) +
      (∑ i ∈ A.erase g, ((lateSet P x z e g d g i).card:ℝ)) / ((A.card:ℝ)-3))
    (oi : ∀ g ∈ O, ∀ d ∈ A, u g d ≤
      (∑ j ∈ A.erase d, ((Direct.bad P x g d d {d,j}).card:ℝ)) / ((A.card:ℝ)-1) +
      6*T1 n/((n:ℝ)-1) +
      (∑ j ∈ A.erase d, ((lateSet P x z e g d d j).card:ℝ)) / ((A.card:ℝ)-1))
    (oo : ∀ g ∈ O, ∀ d ∈ O, u g d ≤
      (∑ i ∈ A, ∑ j ∈ A.erase i, ((Direct.bad P x g d i {i,j}).card:ℝ)) /
        ((A.card:ℝ)*(A.card-1)) + F2 n +
      (∑ i ∈ A, ∑ j ∈ A.erase i, ((lateSet P x z e g d i j).card:ℝ)) /
        ((A.card:ℝ)*(A.card-1))) :
    allRows A O u ≤ Direct.cost P x A O +
      (F1 n*(P.missing x).card*(O.card:ℝ) + F2 n*(O.card:ℝ)*(O.card-1)) +
      lateCost P x z e A O := by
  have one := sum_le_sum (s:=A) (fun g hg => sum_le_sum (s:=A.erase g)
    (fun d hd => ii g hg d (mem_erase.mp hd).2))
  have pair (c) (hc : c ∈ O) (i) (hi : i ∈ A) : u i c + u c i ≤
      ((∑ j ∈ A.erase i, ((Direct.bad P x i c j {i,j}).card:ℝ)) / ((A.card:ℝ)-1) +
      (∑ j ∈ A.erase i, ((Direct.bad P x c i i {i,j}).card:ℝ)) / ((A.card:ℝ)-1)) + F1 n +
      ((∑ j ∈ A.erase i, ((lateSet P x z e i c i j).card:ℝ)) / ((A.card:ℝ)-3) +
      (∑ j ∈ A.erase i, ((lateSet P x z e c i i j).card:ℝ)) / ((A.card:ℝ)-1)) := by
    refine (add_le_add (io i hi c hc) (oi c hc i hi)).trans ?_
    unfold F1
    exact le_of_eq (by ring)
  have middle (c) (hc : c ∈ O) := sum_le_sum (pair c hc)
  have mid (c) (hc : c ∈ O) : (∑ i ∈ A, (u i c + u c i)) ≤
      (Direct.mix P x A c:ℝ) / ((A.card:ℝ)-1) + (A.card:ℝ)*F1 n +
      (∑ i ∈ A, ((∑ j ∈ A.erase i, ((lateSet P x z e i c i j).card:ℝ)) / ((A.card:ℝ)-3) +
      (∑ j ∈ A.erase i, ((lateSet P x z e c i i j).card:ℝ)) / ((A.card:ℝ)-1))) := by
    rw [← mix_rewrite]
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul] using middle c hc
  have two := sum_le_sum mid
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at two
  have three := sum_le_sum (s:=O) (fun g hg => sum_le_sum (s:=O.erase g)
    (fun d hd => oo g hg d (mem_erase.mp hd).2))
  simp only [sum_add_distrib] at three
  rw [escape_two] at three
  have p : (11:ℝ) ≤ n := by exact_mod_cast hn
  have nonneg : 0 ≤ F1 n := by
    have p1 : 0 < (n:ℝ)-1 := by linarith
    have p3 : 0 < (n:ℝ)-3 := by linarith
    unfold F1
    positivity
  have cs := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) nonneg)
    (Nat.cast_nonneg (α:=ℝ) O.card)
  unfold allRows lateCost Direct.cost Direct.outer
  simp only [Nat.cast_sum]
  linarith only [one,two,three,cs]

end
end V6.DCount.Dispatch
