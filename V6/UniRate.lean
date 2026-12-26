import V6.UniBase
namespace V6.Uni
open Color Graph Graph.Chain Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z t w : V}

open Loss

theorem data_exists (h : G.Critical D) (hd : 36 ≤ D) : Nonempty (Data G D) := by
  obtain ⟨π,p⟩ := LowSquare.realize h univ
  have fr (x y) (hy : y ∈ G.N x) := p x (mem_univ _) y hy
  have me (x y : V) : ∃ e : Fin D, y ∈ G.N x → (π x y).miss y e := by
    by_cases hy : y ∈ G.N x
    · obtain ⟨e,he⟩ := exists_miss_end (fr x y hy).B.empty
        (((fr x y hy).deg y).le.trans (h.cap y))
      exact ⟨e,fun _ => he⟩
    · exact ⟨⟨0,by omega⟩,fun z => (hy z).elim⟩
  exact ⟨π,fun x y => (me x y).choose,fr,fun x y => (me x y).choose_spec⟩

theorem long_card {P : Color V D} {e : Fin D} (h : G.Critical D)
    (f : Frame G P x y) (he : P.miss y e) :
    1 ≤ (longV P x y e).card ∧ (longV P x y e).card + 1 ≤ G.deg x := by
  have se : P.sees x e := by
    by_contra ne
    exact f.B.block.disj f.B.ne f.B.empty ne he
  obtain ⟨z,hz⟩ := se
  refine ⟨card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,e,hz,.inl he⟩⟩,?_⟩
  have zc := (Initial.Z_size_eq f.B e).2
  have d := (base_sizes h f he).1
  omega

theorem q_range (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (hy : y ∈ G.N x) :
    1/(D:ℝ) ≤ q r x y ∧ q r x y ≤ s G D x-1/(D:ℝ) := by
  let P := r.π x y
  let e := r.η x y
  let c : Space P x y → ℝ := fun Q => (longV Q.val x y e).card
  have dp : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have cp : (0:ℝ) < Fintype.card (Space P x y) := Nat.cast_pos.mpr Fintype.card_pos
  have bounds (Q : Space P x y) : 1 ≤ c Q ∧ c Q ≤ (G.deg x:ℝ)-1 := by
    obtain ⟨u,v⟩ := long_card h (LowSquare.sample (r.frame x y hy) Q)
      ((Q.property.2.2 e).mpr (r.miss x y hy))
    unfold c
    exact ⟨by exact_mod_cast u,le_sub_iff_add_le.mpr (by exact_mod_cast v)⟩
  have l := sum_le_sum (s := univ) fun Q _ => (bounds Q).1
  have u := sum_le_sum (s := univ) fun Q _ => (bounds Q).2
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at l u
  change 1/(D:ℝ) ≤ 1/(D:ℝ)*mean c ∧ 1/(D:ℝ)*mean c ≤ (G.deg x:ℝ)/D-1/(D:ℝ)
  have p := (div_pos one_pos dp).le
  constructor
  · exact le_mul_of_one_le_right p ((one_le_div cp).mpr l)
  · have cap : mean c ≤ (G.deg x:ℝ)-1 := (div_le_iff₀ cp).mpr (by rwa [mul_comm])
    exact (mul_le_mul_of_nonneg_left cap p).trans_eq (by ring)

end
end V6.Uni
