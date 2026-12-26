import V6.RetainPostFull
import V6.FDirectEscapeSum

/-! Removing the conditioning on the original protected colors. The
factor (k-1)/(n-3) dominates the cost of one further conditioned draw
and the cost of two unrestricted draws when k ≤ n+2. -/
namespace V6.DCount.Dispatch
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D k n : ℕ} {A U : Finset (Fin D)}

private theorem scale {r s x y c : ℝ} (rp : 0 < r) (sp : 0 < s)
    (cap : s ≤ c * r) (px : 0 ≤ x) (xy : x ≤ y) : x / r ≤ c * (y / s) := by
  refine (div_le_div_of_nonneg_right xy rp.le).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ rp sp]
  exact (mul_le_mul_of_nonneg_left cap (px.trans xy)).trans_eq (by ring)

private theorem multipliers {n k u : ℝ} (hn : 11 ≤ n) (nk : n ≤ k)
    (kn : k ≤ n+2) (nu : n ≤ u) :
    let c := (k-1)/(n-3)
    1 ≤ c ∧ k-1 ≤ c*(u-3) ∧ k-1 ≤ c*(u-1) ∧ k*(k-1) ≤ c*(u*(u-1)) := by
  let c := (k-1)/(n-3)
  have hp : 0 < n-3 := by linarith
  have one : 1 ≤ c := (le_div_iff₀ hp).mpr (by linarith)
  have nn : 0 ≤ c := by linarith
  have eq : c * (n-3) = k-1 := div_mul_cancel₀ _ hp.ne'
  refine ⟨one,eq.ge.trans (mul_le_mul_of_nonneg_left (by linarith) nn),
    eq.ge.trans (mul_le_mul_of_nonneg_left (by linarith) nn),?_⟩
  have rel : k * (n-3) ≤ u*(u-1) := by
    calc
      _ ≤ (n+2)*(n-3) := mul_le_mul_of_nonneg_right kn hp.le
      _ ≤ n*(n-1) := by nlinarith
      _ ≤ u*(u-1) := mul_le_mul nu (by linarith) (by linarith) (by linarith)
  calc
    _ = c*(k*(n-3)) := by rw [← eq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left rel nn

private theorem plain_sub (sub : U ⊆ A) (L : Fin D → ℝ) (nn : ∀ i, 0 ≤ L i) (i : Fin D) :
    (∑ j ∈ U.erase i, L j) ≤ ∑ j ∈ A.erase i, L j :=
  sum_le_sum_of_subset_of_nonneg (erase_subset_erase i sub) (fun j _ _ => nn j)

private theorem pairs_sub (sub : U ⊆ A) (L : Fin D → Fin D → ℝ) (nn : ∀ i j, 0 ≤ L i j) :
    (∑ i ∈ U, ∑ j ∈ U.erase i, L i j) ≤ ∑ i ∈ A, ∑ j ∈ A.erase i, L i j :=
  (sum_le_sum fun i _ => plain_sub sub (L i) (nn i) i).trans
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sum_nonneg fun _ _ => nn _ _)

/-- One row with its actual list U. This bound is pointwise in the
coloring, including when U depends on the coloring. -/
theorem drop_row (P : Color V D) (x z : V) (e : Fin D) (O : Finset (Fin D))
    (sub : U ⊆ A) (size : n ≤ U.card) (hk : A.card = k)
    (hn : 11 ≤ n) (nk : n ≤ k) (kn : k ≤ n+2) :
    lateCost P x z e U O ≤ ((k:ℝ)-1)/(n-3) * fullCost A O (rowCost P x z e) := by
  let c := ((k:ℝ)-1)/(n-3)
  let L := rowCost P x z e
  have nn (g d i j) : 0 ≤ L g d i j := Nat.cast_nonneg _
  have pn : (11:ℝ) ≤ n := by exact_mod_cast hn
  have ns : (n:ℝ) ≤ U.card := by exact_mod_cast size
  have nkr : (n:ℝ) ≤ k := by exact_mod_cast nk
  have knr : (k:ℝ) ≤ n+2 := by exact_mod_cast kn
  obtain ⟨one,one₁,one₂,both⟩ := multipliers pn nkr knr ns
  have qp : 0 < (k:ℝ)-1 := by linarith
  have cp : 0 ≤ c := le_trans zero_le_one one
  unfold lateCost fullCost
  rw [hk,mul_add,mul_add]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (pairs_sub sub (fun i j => L i j i j) (fun _ _ => nn _ _ _ _)).trans
      (le_mul_of_one_le_left (sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _ _) one)
  · rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · refine sum_le_sum fun i _ => ?_
      rw [mul_add]
      exact add_le_add (scale (by linarith) qp one₁
        (sum_nonneg fun _ _ => nn _ _ _ _) (plain_sub sub (L i t i) (nn i t i) i))
        (scale (by linarith) qp one₂
        (sum_nonneg fun _ _ => nn _ _ _ _) (plain_sub sub (L t i i) (nn t i i) i))
    · intro i _ _
      exact mul_nonneg cp (add_nonneg
        (div_nonneg (sum_nonneg fun _ _ => nn _ _ _ _) qp.le)
        (div_nonneg (sum_nonneg fun _ _ => nn _ _ _ _) qp.le))
  · rw [mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun d _ => scale (mul_pos (by linarith) (by linarith))
      (mul_pos (by linarith) qp) both
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _ _ _)
      (pairs_sub sub (L g d) (nn g d))

theorem drop_cost (P : Color V D) (x : V) (e : Fin D) (S : Finset V)
    (U : V → Finset (Fin D)) (sub : ∀ z ∈ S, U z ⊆ P.missing x)
    (size : ∀ z ∈ S, n ≤ (U z).card) (hk : (P.missing x).card = k)
    (hn : 11 ≤ n) (nk : n ≤ k) (kn : k ≤ n+2) :
    (∑ z ∈ S, lateCost P x z e (U z) (P.outside x e)) ≤
      ((k:ℝ)-1)/(n-3) * fullCost (P.missing x) (P.outside x e) (openCost P x e) := by
  have b := sum_le_sum (s := S) (fun z hz =>
    drop_row P x z e (P.outside x e) (sub z hz) (size z hz) hk hn nk kn)
  rw [← mul_sum] at b
  refine b.trans (mul_le_mul_of_nonneg_left (sum_rowCost P x e S (by omega)) ?_)
  have pn : (11:ℝ) ≤ n := by exact_mod_cast hn
  have nkr : (n:ℝ) ≤ k := by exact_mod_cast nk
  exact div_nonneg (by linarith) (by linarith)

end
end V6.DCount.Dispatch