import V6.JointOmitMean

/-! The omitted-color estimate at any fixed set of source vertices and
any fixed set of large terminals. Its sparse form bounds the number
of candidate ordered edges by d times the local cutoff. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t v u : V} {d h e : Fin D} {E : Finset (V × V)}

def possible (G : Graph V) (x : V) (X T : Finset V) :=
  (X ×ˢ T.erase x).filter fun r => G.adj r.1 r.2

theorem possible_sum (G : Graph V) (x : V) (X T : Finset V) (a : V → V → ℝ) :
    (∑ r ∈ possible G x X T, a r.1 r.2) =
      ∑ v ∈ X, ∑ t ∈ G.N v ∩ T.erase x, a v t := by
  rw [possible,sum_filter,sum_product]
  apply sum_congr rfl
  intro v _
  have eq : G.N v ∩ T.erase x = (T.erase x).filter (G.adj v) := by
    ext t
    simp [and_comm]
  rw [eq,sum_filter]

theorem possible_card (G : Graph V) (x : V) (X T : Finset V) :
    ((possible G x X T).card:ℝ) =
      ∑ v ∈ X, ((G.N v ∩ T.erase x).card:ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using possible_sum G x X T (fun _ _ => 1)

def omitWeight (G : Graph V) (P : Color V D) (x : V) (X T : Finset V) (h : Fin D) :=
  ∑ v ∈ X, ∑ t ∈ G.N v ∩ T.erase x, if P.edge v t h then (G.p D t:ℝ) else 0

theorem omitted_eq (G : Graph V) (P : Color V D) (x : V) (X T : Finset V) (h : Fin D) :
    omitted G P (possible G x X T) h = omitWeight G P x X T h :=
  possible_sum G x X T (fun v t => if P.edge v t h then (G.p D t:ℝ) else 0)

theorem omit_bound (b : Frame G P x y) (X T : Finset V) (h : Fin D) :
    mean (fun Q : Space P x y => omitWeight G Q.val x X T h) ≤
      (∑ v ∈ X, ((G.N v ∩ T.erase x).card:ℝ)) + 4*D := by
  simpa only [omitted_eq,possible_card] using omit_edges b (possible G x X T) h

theorem omit_eta (b : Frame G P x y) (X T : Finset V) (he : P.miss y h) :
    mean (fun Q : Space P x y => omitWeight G Q.val x X T h) ≤
      (∑ v ∈ X, ((G.N v ∩ T.erase x).card:ℝ)) + G.deg x := by
  have tx (r) (hr : r ∈ possible G x X T) : r.2 ≠ x :=
    (mem_erase.mp (mem_product.mp (mem_filter.mp hr).1).2).1
  simpa only [omitted_eq,possible_card] using omit_edges_eta b he tx

variable {X T : Finset V} {c : ℝ}

theorem sparse_possible (sub : X ⊆ (G.N x).erase y)
    (hc : 0 ≤ c) (sparse : ∀ v ∈ X, ((G.N v ∩ T).card:ℝ) ≤ c) :
    (∑ v ∈ X, ((G.N v ∩ T.erase x).card:ℝ)) ≤ (G.deg x:ℝ)*c := by
  have step (v) (hv : v ∈ X) : ((G.N v ∩ T.erase x).card:ℝ) ≤ c :=
    (Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _) (erase_subset _ _)))).trans
      (sparse v hv)
  have b := sum_le_card_nsmul X _ c step
  rw [nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (sub.trans (erase_subset _ _)))) hc)

theorem omit_sparse (b : Frame G P x y) (h : Fin D) (sub : X ⊆ (G.N x).erase y)
    (hc : 0 ≤ c) (sparse : ∀ v ∈ X, ((G.N v ∩ T).card:ℝ) ≤ c) :
    mean (fun Q : Space P x y => omitWeight G Q.val x X T h) ≤
      (G.deg x:ℝ)*c + 4*D :=
  (omit_bound b X T h).trans (add_le_add (sparse_possible sub hc sparse) le_rfl)

theorem omit_sparse_eta (b : Frame G P x y) (he : P.miss y h) (sub : X ⊆ (G.N x).erase y)
    (hc : 0 ≤ c) (sparse : ∀ v ∈ X, ((G.N v ∩ T).card:ℝ) ≤ c) :
    mean (fun Q : Space P x y => omitWeight G Q.val x X T h) ≤
      (G.deg x:ℝ)*c + G.deg x :=
  (omit_eta b X T he).trans (add_le_add (sparse_possible sub hc sparse) le_rfl)

end
end V6.Joint
