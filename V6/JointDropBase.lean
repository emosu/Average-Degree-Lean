import V6.JointKept
import V6.JointOmit
import V6.ForcedMean

/-! Terminal weights and the cost of deleting omitted colors. The threshold for
sparse vertices is imposed after removing the forbidden terminal x. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t v u : V} {d h e : Fin D} {E : Finset (V × V)}
variable {fixed : Bool} {I : Finset (Fin D)} {l : ℕ}

def L₀ (G : Graph V) (D : ℕ) (t : V) : ℝ :=
  min (G.p D t:ℝ) (2*(D:ℝ)/3)

def Yraw (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) : ℝ :=
  ∑ v ∈ primed G P x y e fixed I l, ∑ t ∈ (G.N v).erase x, L₀ G D t

def dropColors (P : Color V D) (x : V) (e : Fin D) (fixed : Bool) : Finset (Fin D) :=
  if fixed then insert e (P.missing x) else {e}

def dropWeight (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) : ℝ :=
  ∑ v ∈ primed G P x y e fixed I l, ∑ t ∈ (G.N v).erase x,
    if ∃ h ∈ dropColors P x e fixed, P.edge v t h then L₀ G D t else 0

def largeT (G : Graph V) (D : ℕ) (x : V) : Finset V :=
  univ.filter fun t => t ≠ x ∧ (Real.log D)^2 ≤ (G.p D t:ℝ)

def sparseV (G : Graph V) (D : ℕ) (x y : V) : Finset V :=
  ((G.N x).erase y).filter fun v =>
    ((G.N v ∩ largeT G D x).card:ℝ) ≤ (D:ℝ)/Real.log D

def sparseEdgeError (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) : ℝ :=
  ∑ h ∈ dropColors P x e fixed, omitWeight G P x (sparseV G D x y) (largeT G D x) h

theorem L₀_nonneg (G : Graph V) (D : ℕ) (t : V) : 0 ≤ L₀ G D t :=
  le_min (Nat.cast_nonneg _) (by positivity)

theorem L₀_le (G : Graph V) (D : ℕ) (t : V) : L₀ G D t ≤ D :=
  (min_le_left _ _).trans (Nat.cast_le.mpr (by unfold Graph.p; omega))

theorem primed_subset_erase (b : Frame G P x y) :
    primed G P x y e fixed I l ⊆ (G.N x).erase y := by
  intro v hv
  obtain ⟨a,ev,_⟩ := candidate_iff.mp (mem_filter.mp (mem_filter.mp hv).1).1
  exact mem_erase.mpr ⟨fun eq => b.B.empty ⟨_,eq ▸ ev⟩, mem_N.mpr (b.edge ev)⟩

theorem drop_expand (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) :
    dropWeight G P x y e fixed I l =
    ∑ h ∈ dropColors P x e fixed, ∑ v ∈ primed G P x y e fixed I l,
      ∑ t ∈ (G.N v).erase x, if P.edge v t h then L₀ G D t else 0 := by
  unfold dropWeight
  rw [sum_comm (s := dropColors P x e fixed)]
  apply sum_congr rfl
  intro v _
  rw [sum_comm (s := dropColors P x e fixed)]
  apply sum_congr rfl
  intro t _
  split
  · next a =>
      obtain ⟨h,m,ev⟩ := a
      rw [sum_eq_single_of_mem h m, if_pos ev]
      intro i _ ne
      exact if_neg (fun ei => ne (P.uniq ei ev))
  · next a =>
      exact (sum_eq_zero fun i mi => if_neg (fun ei => a ⟨i,mi,ei⟩)).symm

omit [Fintype V] in
theorem row_edge_le (P : Color V D) (v : V) (h : Fin D) (T : Finset V)
    (a : V → ℝ) {C : ℝ} (hc : 0 ≤ C) (ha : ∀ t ∈ T, a t ≤ C) :
    (∑ t ∈ T, if P.edge v t h then a t else 0) ≤ C := by
  rw [← sum_filter]
  have one : (T.filter (fun t => P.edge v t h)).card ≤ 1 :=
    card_le_one.mpr fun t ht u hu => P.det (mem_filter.mp ht).2 (mem_filter.mp hu).2
  have le := sum_le_card_nsmul (T.filter (fun t => P.edge v t h)) a C
    (fun t ht => ha _ (mem_filter.mp ht).1)
  rw [nsmul_eq_mul] at le
  exact le.trans (mul_le_of_le_one_left hc (by exact_mod_cast one))

theorem drop_crude (b : Frame G P x y) (e : Fin D) (fixed : Bool)
    (I : Finset (Fin D)) (l : ℕ) :
    dropWeight G P x y e fixed I l ≤
      ((dropColors P x e fixed).card:ℝ)*G.deg x*D := by
  rw [drop_expand,mul_assoc,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro h _
  have size : ((primed G P x y e fixed I l).card:ℝ) ≤ G.deg x :=
    Nat.cast_le.mpr (card_le_card ((primed_subset_erase b).trans (erase_subset _ _)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right size (Nat.cast_nonneg D))
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun v _ => row_edge_le P v h _ _
    (Nat.cast_nonneg _) (fun t _ => L₀_le _ _ _)

theorem sparseError_nonneg (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) : 0 ≤ sparseEdgeError G P x y e fixed := by
  unfold sparseEdgeError omitWeight
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    ite_nonneg (Nat.cast_nonneg _) le_rfl

theorem sparse_mean_fixed (b : Frame G P x y) (hd : 1 < D) (e : Fin D) :
    mean (fun Q : Space P x y => sparseEdgeError G Q.val x y e true) ≤
      ((dropColors P x e true).card:ℝ) * ((G.deg x:ℝ)*D/Real.log D + 4*D) := by
  have hl := Real.log_pos (show (1:ℝ) < D by exact_mod_cast hd)
  have sa (Q : Space P x y) : dropColors Q.val x e true = dropColors P x e true := by
    have mx : Q.val.missing x = P.missing x := by
      ext i
      simp only [mem_missing,Q.property.2.1]
    simp only [dropColors,mx]
  simp only [sparseEdgeError,sa]
  rw [mean_finsum _ (fun Q : Space P x y => fun h =>
    omitWeight G Q.val x (sparseV G D x y) (largeT G D x) h),← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro h _
  rw [mul_div_assoc]
  exact omit_sparse b h (filter_subset _ _) (by positivity) fun v hv => (mem_filter.mp hv).2

theorem sparse_mean_unbounded (b : Frame G P x y) (hd : 1 < D) (he : P.miss y e) :
    mean (fun Q : Space P x y => sparseEdgeError G Q.val x y e false) ≤
      (G.deg x:ℝ)*D/Real.log D + G.deg x := by
  have hl := Real.log_pos (show (1:ℝ) < D by exact_mod_cast hd)
  simp only [sparseEdgeError,dropColors,Bool.false_eq_true, if_false,sum_singleton]
  rw [mul_div_assoc]
  exact omit_sparse_eta b he (filter_subset _ _) (by positivity) fun v hv => (mem_filter.mp hv).2

end
end V6.Joint
