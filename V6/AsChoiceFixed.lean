import V6.AsChoice
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint FailWalk DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n k N M : ℕ} {P : Color V D} {G : Graph V}
    {x y v t : V} {e : Fin D} {A I : Finset (Fin D)} {ε : ℝ}


def dirty (G : Graph V) (D : ℕ) (x : V) :=
  (G.N x).filter fun y => ¬ ((G.p D y:ℝ) ≤ Real.log D ∧ Tp G D y ≤ Real.log D)

def slack (G : Graph V) (D M : ℕ) (ε : ℝ) (x : V) :=
  2*ε + if G.p D x ≤ M then spot D (dirty G D x) else 0

theorem discarded (f : Frame G P x y) (e : Fin D) (I : Finset (Fin D)) (l : ℕ) :
    (candidates P x y e true I l).card ≤ (primed G P x y e true I l).card +
      (dirty G D x).card + ∑ i ∈ P.missing x, ((P.allNbr x y y).filter (P.miss · i)).card := by
  let C := candidates P x y e true I l
  let U := kept P x y e true I l
  let Z := primed G P x y e true I l
  have isub : U ⊆ C := filter_subset _ _
  have yc : U ⊆ Z ∪ dirty G D x := by
    intro v hv
    by_cases good : (G.p D v:ℝ) ≤ Real.log D ∧ Tp G D v ≤ Real.log D
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,fun _ => good⟩)
    obtain ⟨a,ev,_⟩ := candidate_iff.mp (isub hv)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_N.mpr (f.edge ev),good⟩)
  have bad (v : V) (hv : v ∈ C \ U) : ∃ u ∈ P.allNbr x y y,
      (∃ a, P.edge x v a ∧ P.edge y u a) ∧ ∃ i ∈ P.missing x, P.miss u i := by
    obtain ⟨m,b⟩ := mem_sdiff.mp hv
    have n : ¬ ∀ a u, P.edge x v a → P.edge y u a → ∀ i ∈ P.missing x, P.sees u i :=
      fun h => b (mem_filter.mpr ⟨m,fun _ => h⟩)
    push_neg at n
    obtain ⟨a,u,p,q,i,hi,ni⟩ := n
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,.inl ⟨a,q⟩,fun h => f.B.empty ⟨_,h ▸ P.symm q⟩,
      (adj_ne ⟨a,q⟩).symm⟩,⟨a,p,q⟩,i,hi,ni⟩
  let Y (i : Fin D) := (P.allNbr x y y).filter (P.miss · i)
  have less : (C \ U).card ≤ ((P.missing x).biUnion Y).card := by
    refine card_le_card_of_injOn (fun v => if h : v ∈ C \ U then (bad v h).choose else v) ?_ ?_
    · intro v hv
      simp only [dif_pos hv]
      obtain ⟨m,_,i,hi,ni⟩ := (bad v hv).choose_spec
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨m,ni⟩⟩
    intro v hv w hw eq
    simp only [dif_pos (show v ∈ C \ U from hv),dif_pos (show w ∈ C \ U from hw)] at eq
    obtain ⟨a,p,q⟩ := (bad v hv).choose_spec.2.1
    obtain ⟨b,r,s⟩ := (bad w hw).choose_spec.2.1
    rw [eq] at q
    exact P.det ((P.uniq q s) ▸ p) r
  rw [← card_sdiff_add_card_eq_card isub,add_comm]
  exact Nat.add_le_add ((card_le_card yc).trans (card_union_le _ _)) (less.trans card_biUnion_le)

theorem fixed_spot (c : Choice G D x ε) (crit : G.Critical D) (f : Frame G P x y)
    (hd : 2 ≤ D) (good : Tp G D y ≤ Real.log D) (hm : G.p D x ≤ M)
    (small : priceError D (P.missing x).card ≤ ε)
    (ok : ActiveEvent G P x y e true I l 24 ε) :
    mean (fun Q : Space P x y => spot D (candidates Q.val x y e true I l)) ≤
      c.q + slack G D M ε x := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := forced_inside_graph f.B hd f.E (by
    rw [mul_comm]; exact (div_le_iff₀ dp).mp good)
  let B := fun Q : Space P x y => ∑ i ∈ P.missing x, Q.val.missesOn (P.allNbr x y y) i
  have m := mean_linear_bound
    (fun Q : Space P x y => spot D (candidates Q.val x y e true I l))
    (fun Q => spot D (primed G Q.val x y e true I l)) B (1/D) (spot D (dirty G D x)) (by
      intro Q
      have b := discarded (LowSquare.sample f Q) e I l
      have eq : Q.val.allNbr x y y = P.allNbr x y y := by
        ext t
        simp only [allNbr,mem_filter,aug,Q.property.1]
      rw [space_A Q,eq] at b
      have t := div_le_div_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr b) dp.le
      simp only [Nat.cast_add,Nat.cast_sum] at t
      unfold spot B missesOn
      exact t.trans_eq (by ring))
  have w : (1/(D:ℝ))*mean B ≤ ε := by
    rw [one_div,inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right h dp.le).trans small
  rw [slack,if_pos hm]
  linarith only [m,w,c.compare_mean crit f ok]

end
end V6.Asym