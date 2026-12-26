import V6.UniKMark

/-! The contribution of all low vertices in U to the energy of W-P.
The witness K is K₀ at c₀ = 1/2. -/
namespace V6.Uni
open Color Graph Graph.Chain Finset DCount LowSquare Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U T : Finset V}
  {x y z : V} {π : V → V → Color V D} {B : Color V D}

theorem low_share (h : G.Critical D) (low : 3 * G.deg x < D) :
    s G D x ≤ 1/3 := by
  have pos : (0:ℝ) < D := by exact_mod_cast lt_of_lt_of_le (h.deg_pos x) (h.cap x)
  rw [s,div_le_iff₀ pos]
  linarith only [show 3 * (G.deg x:ℝ) < D by exact_mod_cast low]

theorem mark_L (h : G.Critical D) (hd : 36 ≤ D) (hs : s G D x ≤ 1/3) :
    Uniform.L (s G D x) (1/(G.p D x:ℝ)) = LowTail.L (s G D x) D := by
  have p := Initial.low_size h hd hs
  have u := (h.normalized hd x).u_eq (by omega)
  unfold Uniform.L LowTail.L LowTail.a s
  dsimp only
  rw [u,mul_one_div]

theorem mark_row (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (P : V → ℝ) (hp : ∀ z, P z ≤ 11/12 * J G D U z)
    (hx : x ∈ lows G D U) (hy : y ∈ G.N x) :
    1-s G D x ≤ 2*(1/2)*markAvg (r.π x y) x y (fun z => W G D U z - P z)
      - (1/2)^2*LowTail.L (s G D x) D := by
  obtain ⟨xu,low⟩ := mem_filter.mp hx
  have hs := low_share h low
  have avg := mark_average h hd P hp xu hy (r.frame x y hy) (r.miss x y hy) hs
  have target := ((h.lemma_4_4 hd).2 x).2.1 hs
  rw [← mark_L h hd hs]
  exact target.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left avg (by norm_num)) _)

theorem mark_bonus (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (P : V → ℝ) (hp : ∀ z, P z ≤ 11/12 * J G D U z) (hx : x ∈ lows G D U) :
    bonus G D x ≤ f G D x * g G D x / G.deg x *
      ∑ y ∈ G.N x, (2*(1/2)*markAvg (r.π x y) x y (fun z => W G D U z - P z)
        - (1/2)^2*LowTail.L (s G D x) D) := by
  have low := (mem_filter.mp hx).2
  have gp := g_nonneg h low
  have dx := degpos h x
  have w : 0 ≤ f G D x * g G D x / G.deg x :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) gp) dx.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum fun _ hy => mark_row h hd r P hp hx hy) w)
  rw [sum_const,nsmul_eq_mul,← show G.deg x = (G.N x).card from rfl,← mul_assoc,
    div_mul_cancel₀ _ dx.ne',mark_weight h low,bonus]
  have s1 := low_share h low
  refine mul_le_mul_of_nonneg_right (max_le (le_add_of_nonneg_right gp) ?_)
    (by linarith only [s1])
  have a : 3 * (G.deg x:ℝ) < D := by exact_mod_cast low
  exact add_nonneg (sub_nonneg.mpr a.le) gp

theorem bonus_lows (G : Graph V) (D : ℕ) (U : Finset V) :
    ∑ x ∈ U, bonus G D x = ∑ x ∈ lows G D U, bonus G D x := by
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx nx
  have b : D ≤ 3 * G.deg x := le_of_not_gt (fun lo => nx (mem_filter.mpr ⟨hx,lo⟩))
  have p : (D:ℝ) ≤ 3 * (G.deg x:ℝ) := by exact_mod_cast b
  rw [bonus,max_eq_right (sub_nonpos.mpr p),zero_mul]

theorem k_bound_explicit (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (U : Finset V) (P : V → ℝ) (hp : ∀ z, P z ≤ 11/12 * J G D U z) :
    (∑ x ∈ U, bonus G D x) ≤
      energy (fun z => W G D U z - P z) (K₀ G (lows G D U) r.π (1/2)) := by
  have small : ∀ x ∈ lows G D U, 3*G.deg x < D := fun _ hx => (mem_filter.mp hx).2
  have p : Realizes G (lows G D U) r.π := fun x _ y hy => r.frame x y hy
  have square := (LCount.lemma_3_5 h (by omega) small p (1/2)).1
  rw [bonus_lows G D U]
  refine (sum_le_sum fun _ hx => mark_bonus h hd r P hp hx).trans ?_
  exact markcommon_row h p _ (1/2) (fun x => LowTail.L (s G D x) D) square

theorem k_bound (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (U : Finset V) (P : V → ℝ) (hp : ∀ z, P z ≤ 11/12 * J G D U z) :
    ∃ K : V → ℝ, (∑ x ∈ U, bonus G D x) ≤ energy (fun z => W G D U z - P z) K :=
  ⟨K₀ G (lows G D U) r.π (1/2),k_bound_explicit h hd r U P hp⟩

end
end V6.Uni
