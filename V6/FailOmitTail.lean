import V6.FailOmitMoment

/-! A simultaneous bound for every ordered pair of colors on one fixed
set of edges with at most D distinct sources. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}

def allTilt (P : Color V D) (E : Finset (V × V)) (e : ℝ) : ℝ :=
  ∑ i, ∑ j, tilt P E i j e

theorem allTilt_le (he : 0 ≤ e) (hu : e ≤ 1) (E : Finset (V × V)) :
    (∑ Q : Space P x y, allTilt Q.val E e) ≤
      (D : ℝ)^2 * Fintype.card (Space P x y) := by
  unfold allTilt
  rw [sum_comm]
  have hl (i : Fin D) :
      (∑ Q : Space P x y, ∑ j, tilt Q.val E i j e) ≤
        (D : ℝ) * Fintype.card (Space P x y) := by
    rw [sum_comm]
    simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun j _ =>
      tilt_bound (P := P) (x := x) (y := y) he hu E i j)
  have hh := sum_le_sum (s := univ) fun i _ => hl i
  simpa [nsmul_eq_mul, sq, mul_assoc] using hh

theorem tilt_le_allTilt (Q : Color V D) (E : Finset (V × V)) (i j : Fin D) (e : ℝ) :
    tilt Q E i j e ≤ allTilt Q E e := by
  refine le_trans (single_le_sum (f := fun k => tilt Q E i k e)
    (fun k _ => (tilt_pos _ _ _ _ _).le) (mem_univ j)) ?_
  exact single_le_sum (f := fun k => ∑ l, tilt Q E k l e)
    (fun k _ => sum_nonneg fun l _ => (tilt_pos _ _ _ _ _).le) (mem_univ i)

private theorem exp_growth (r : ℝ) (h : 0 < r) :
    (r/768)^24 ≤ exp (r/32) := by
  have hl : r/768 ≤ exp (r/768) := by linarith only [add_one_le_exp (r/768)]
  refine le_trans (pow_le_pow_left₀ (by positivity) hl 24) ?_
  rw [← exp_nat_mul]
  apply le_of_eq
  congr 1
  norm_num
  ring

private theorem separation (Q : Color V D) {E : Finset (V × V)} (hs : (E.image Prod.fst).card ≤ D)
    (r : ℝ) (hr : 4 ≤ r) (hc : r^3 = D) (i j : Fin D)
    (hd : r^2 < Y Q E i j - Y Q E j i) :
    (D : ℝ)^8 / 768^24 ≤ allTilt Q E (1/(4*r)) := by
  have hp : 0 < r := by linarith
  have hm : 1/(4*r) * Y Q E i j ≤ r^2/4 := by
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ (by positivity : 0 < 4*r)).mpr
    linarith only [hc, Y_cap hs Q i j]
  have hb : r^2 / 2 ≤ imbalance Q E i j (1/(4*r)) := by
    unfold imbalance
    linarith only [hd, hm, (show 16 ≤ r^2 by nlinarith)]
  have hu : r / 32 ≤ (1/(4*r))/4 * imbalance Q E i j (1/(4*r)) := by
    rw [show (1/(4*r))/4 * imbalance Q E i j (1/(4*r)) =
      imbalance Q E i j (1/(4*r)) / (16*r) by ring]
    apply (le_div_iff₀ (by positivity : 0 < 16*r)).mpr
    linarith only [hb]
  refine le_trans ?_ (tilt_le_allTilt Q E i j _)
  unfold tilt
  rw [← hc, ← pow_mul, show 3*8=24 from rfl, ← div_pow]
  exact (exp_growth r hp).trans (exp_le_exp.mpr hu)

/-- Failure of the simultaneous bound on the absolute differences. -/
def outliers (P : Color V D) (x y : V) (E : Finset (V × V)) :
    Finset (Space P x y) :=
  univ.filter fun Q => ∃ i j, (D : ℝ)^(2/3 : ℝ) <
    |Y Q.val E i j - Y Q.val E j i|

private theorem cube_root (hd : 64 ≤ D) :
    ∃ r : ℝ, 4 ≤ r ∧ r^3 = D ∧ r^2 = (D : ℝ)^(2/3 : ℝ) := by
  let r := (D : ℝ)^(1/3 : ℝ)
  have hp : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have he : r^3 = D := by
    unfold r
    rw [← rpow_mul_natCast hp]
    norm_num
  refine ⟨r, ?_, he, ?_⟩
  · have hd' : (64 : ℝ) ≤ D := by exact_mod_cast hd
    have hpos : 0 ≤ r := rpow_nonneg hp _
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn hpos (show (3 : ℕ) ≠ 0 by decide)
    linarith
  · unfold r
    rw [← rpow_mul_natCast hp]
    norm_num


theorem Y_tail (P : Color V D) (x y : V) (hsz : (E.image Prod.fst).card ≤ D) (hd : 64 ≤ D) :
    (((outliers P x y E).card : ℝ) / Fintype.card (Space P x y)) ≤
      768^24 / (D : ℝ)^6 := by
  obtain ⟨r,hr,hc,hs⟩ := cube_root hd
  let X := outliers P x y E
  let e := 1/(4*r)
  have hp : 0 < r := by linarith
  have h₀ : 0 ≤ e := by unfold e; positivity
  have h₁ : e ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*r)).mpr (by linarith)
  have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hΩ : (0 : ℝ) < Fintype.card (Space P x y) := by exact_mod_cast Fintype.card_pos
  have hh (Q : Space P x y) (hq : Q ∈ X) : (D : ℝ)^8 / 768^24 ≤ allTilt Q.val E e := by
    obtain ⟨i,j,hij⟩ := (mem_filter.mp hq).2
    have ha : r^2 < |Y Q.val E i j - Y Q.val E j i| := hs ▸ hij
    rcases lt_abs.mp ha with hu | hu
    · exact separation Q.val hsz r hr hc i j hu
    · exact separation Q.val hsz r hr hc j i (by linarith only [hu])
  have hsum : (X.card : ℝ) * ((D : ℝ)^8 / 768^24) ≤
      (D : ℝ)^2 * Fintype.card (Space P x y) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum hh) ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_) (allTilt_le h₀ h₁ E)
    intro Q _ _
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => (tilt_pos _ _ _ _ _).le
  rw [← mul_div_assoc] at hsum
  have hm := (div_le_iff₀ (by positivity : (0:ℝ) < 768^24)).mp hsum
  rw [div_le_div_iff₀ hΩ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (D:ℝ)^2)
  change (X.card : ℝ) * _ * _ ≤ _
  linarith only [hm]

end
end V6.FailOmit
