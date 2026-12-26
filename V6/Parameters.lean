import V6.WeightBounds

/-!
Lemma 6.6. All choices below are explicit functions of the indicated
parameters. The cutoff may be any integer M with 12 ≤ M ≤ 2Δ/3.
Taking s = d/Δ, m = Δ - d recovers the paper's notation. At fixed
roots the coefficients of A are evaluated at s = 1, u = 0, as
specified just below (as:growA). For m ≤ 12 the coefficient is unused.
-/
namespace V6.Weights
noncomputable section

set_option maxHeartbeats 1800000

structure Choice where
  v : ℝ
  j : ℝ
  μ : ℝ

def low : Choice := ⟨2,1/8,2/3⟩
def first (s : ℝ) : Choice := ⟨(3/5)/s,11/30*s,4/5⟩
def second (s : ℝ) : Choice := ⟨(2/3)/s,33/40*s-11/40,4/5⟩
def tail (s : ℝ) : Choice := if s < 1/3 then low else if s ≤ 5/8 then first s else second s
def tOf (m : ℕ) : ℝ := 1 / ((m:ℝ)-3)
def fixed (m : ℕ) : Choice := ⟨vf,vf,μf (tOf m)⟩
def choose (M m : ℕ) (s : ℝ) := if m ≤ M then fixed m else tail s

def u (s : ℝ) := min (1-s) (2/3)
def At (s q : ℝ) := A s (u s) (tail s).v (tail s).j (tail s).μ q
def gain (M m : ℕ) (s q : ℝ) := if m ≤ M then Af (tOf m) q else At s q
def S (Δ : ℝ) (M m : ℕ) (s q : ℝ) :=
  R m * G q + ell Δ m * gain M m s q + max (Δ-3*(Δ*s)) 0 * Z₀ s

def Valid (M m : ℕ) (s : ℝ) : Prop :=
  let w := choose M m s
  vf ≤ w.v ∧ w.v ≤ 2 ∧ 0 < w.j ∧ w.j ≤ vf ∧ 2/5 ≤ w.μ ∧ w.μ ≤ 1 ∧
  (m ≤ M → w.v = vf ∧ w.j = vf ∧ 2*vf ≤ U (tOf m) ∧
    PairTests ((m:ℝ)-2) (R₀ (tOf m)) (B (tOf m)) (ω (tOf m))) ∧
  (M < m → Admissible s (u s) w.v w.j w.μ)

private theorem fixed_interval (m : ℕ) (hm : 13 ≤ m) :
    0 < tOf m ∧ tOf m ≤ 1/10 := by
  have hm' : (13:ℝ) ≤ m := by exact_mod_cast hm
  have h : 0 < (m:ℝ)-3 := by linarith
  exact ⟨one_div_pos.mpr h,(div_le_iff₀ h).mpr (by linarith)⟩

private theorem high_tail (s : ℝ) (hl : 1/3 ≤ s) (hh : s ≤ 1) :
    Admissible s (u s) (tail s).v (tail s).j (tail s).μ ∧
    ∀ q : ℝ, 0 ≤ q → q ≤ s → 1 ≤ At s q := by
  unfold At u tail
  rw [if_neg (not_lt.mpr hl), min_eq_left (by linarith : 1-s ≤ 2/3)]
  by_cases h : s ≤ 5/8
  · rw [if_pos h]
    exact high_first s hl h
  · rw [if_neg h]
    exact high_second s (by linarith) hh

theorem valid (M m : ℕ) (s : ℝ) (hm : 13 ≤ m) (hs : 0 ≤ s) (hh : s ≤ 1) :
    Valid M m s := by
  unfold Valid choose
  dsimp only
  by_cases h : m ≤ M
  · rw [if_pos h]
    obtain ⟨h₁,h₂⟩ := fixed_interval m hm
    have hm' : (13:ℝ) ≤ m := by exact_mod_cast hm
    obtain ⟨hμ,hsign⟩ := fixed_sign (tOf m) h₂
    have hp := pair_tests ((m:ℝ)-2) (by linarith)
    rw [show (m:ℝ)-2-1 = (m:ℝ)-3 by ring] at hp
    refine ⟨le_rfl, by unfold fixed vf; norm_num, by unfold fixed vf; norm_num, le_rfl,
      hμ, ?_, fun _ => ⟨rfl,rfl,hsign,hp⟩, fun hh => False.elim (by omega)⟩
    change μf (tOf m) ≤ 1
    unfold μf
    linarith
  · rw [if_neg h]
    have hw : Admissible s (u s) (tail s).v (tail s).j (tail s).μ := by
      rcases lt_or_ge s (1/3) with hl | hl
      · unfold u tail
        rw [if_pos hl,min_eq_right (by linarith : 2/3 ≤ 1-s)]
        exact low_weights s hs hl.le
      · exact (high_tail s hl hh).1
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,_⟩ := id hw
    exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,fun hm' => False.elim (h hm'),fun _ => hw⟩

/-- The comparison (app:smallcost) with C = 39/8 + 1/9 + 1/100. -/
theorem pointwise (Δ : ℝ) (M m : ℕ) (s q : ℝ) (hΔ : 20 ≤ Δ)
    (hM : (M:ℝ) ≤ 2*Δ/3) (heq : (m:ℝ) = Δ*(1-s))
    (hs : 0 ≤ s) (hh : s ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ s) :
    (m:ℝ) + W m ^ 2 + Dc m ^ 2 ≤ C + S Δ M m s q := by
  by_cases hm : m ≤ 12
  · have hm' : (m:ℝ) ≤ 12 := by exact_mod_cast hm
    have hl : Δ-3*(Δ*s) ≤ 0 := by linarith
    unfold S ell
    rw [if_neg (by omega : ¬13 ≤ m),max_eq_right hl,zero_mul,zero_mul,add_zero,add_zero]
    exact small_cost m hm q
  have hmr : 13 ≤ m := by omega
  have hm' : (13:ℝ) ≤ m := by exact_mod_cast hmr
  apply le_trans (large_cost m hmr)
  apply add_le_add_left
  unfold S R ell gain
  rw [if_neg (by omega : ¬ (3 ≤ m ∧ m ≤ 12)),if_pos hmr,zero_mul,zero_add]
  by_cases hc : m ≤ M
  · have hmM : (m:ℝ) ≤ M := by exact_mod_cast hc
    have hl : Δ-3*(Δ*s) ≤ 0 := by linarith
    unfold L₀
    rw [if_pos hc,min_eq_left (hmM.trans hM),max_eq_right hl,zero_mul,add_zero]
    obtain ⟨ht,hu⟩ := fixed_interval m hmr
    have hfix := mul_le_mul_of_nonneg_left (fixed_gain (tOf m) q ht.le hu)
      (by linarith : 0 ≤ (m:ℝ)-1)
    have hx : ((m:ℝ)-3)*tOf m = 1 := by
      unfold tOf
      have hp : 0 < (m:ℝ)-3 := by linarith
      field_simp
    linarith only [hfix,hx,hu]
  rw [if_neg hc]
  rcases lt_or_ge s (1/3) with hl | hl
  · have hx : 0 ≤ Δ-3*(Δ*s) := by
      linarith [mul_nonneg (by linarith : 0 ≤ Δ) (sub_nonneg.mpr hl.le)]
    unfold L₀ At tail u
    rw [min_eq_right (by linarith : 2*Δ/3 ≤ m),max_eq_left hx,if_pos hl,
      min_eq_right (by linarith : 2/3 ≤ 1-s)]
    dsimp only [low]
    obtain ⟨ha,hb⟩ := low_gain s q hs hl.le hq hq'
    linarith only [ha,heq,mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ Δ)]
  · have hx : Δ-3*(Δ*s) ≤ 0 := by
      linarith [mul_nonneg (by linarith : 0 ≤ Δ) (sub_nonneg.mpr hl)]
    unfold L₀
    rw [min_eq_left (by linarith : (m:ℝ) ≤ 2*Δ/3),max_eq_right hx,zero_mul,add_zero]
    have ha := (high_tail s hl hh).2 q hq hq'
    linarith only [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ (m:ℝ)-1)]

/-- Lemma 6.6, with the admissibility of the actual weights as part of
the conclusion. Any cutoff in the indicated range works. The same
weights apply simultaneously to all allowed q. -/
theorem parameter_bound :
    C < 5 ∧ ψ 0 = 0 ∧
    (∀ m : ℕ, 0 ≤ ψ m ∧ ψ m ≤ 2 ∧
      2*ψ m ≤ 2*(2/15)*I m + vf*max ((m:ℝ)-1) 0 ∧
      F m ≤ min (σ*min (m:ℝ) 12) H) ∧
    ∀ (Δ : ℝ) (M m : ℕ) (s : ℝ), 20 ≤ Δ → 12 ≤ M → (M:ℝ) ≤ 2*Δ/3 →
      (m:ℝ) = Δ*(1-s) → 0 ≤ s → s ≤ 1 →
      (13 ≤ m → Valid M m s) ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ s →
        (m:ℝ) + W m ^ 2 + Dc m ^ 2 ≤ C + S Δ M m s q ∧
        (13 ≤ m →
          let w := choose M m s
          ∀ m' : ℕ, 0 ≤ K w.μ w.j q ∧ K w.μ w.j q ≤ g w.μ w.j q ∧ g w.μ w.j q ≤ 2 ∧
            0 ≤ bx Δ w.μ w.j q m' ∧ bx Δ w.μ w.j q m' ≤ g w.μ w.j q * L₀ Δ m' ∧
            bx Δ w.μ w.j q m' ≤ K w.μ w.j q * L₀ Δ m' + 24) := by
  refine ⟨C_lt,by norm_num [ψ],?_,?_⟩
  · intro m
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := common_weights m
    exact ⟨h₁,h₂,h₃,h₄⟩
  intro Δ M m s hΔ _ hM heq hs hh
  refine ⟨fun hm => valid M m s hm hs hh,?_⟩
  intro q hq hq'
  refine ⟨pointwise Δ M m s q hΔ hM heq hs hh hq hq',?_⟩
  intro hm w m'
  obtain ⟨_,_,hj,hj',hμ,hμ',_⟩ := valid M m s hm hs hh
  exact destination_weights Δ _ _ q m' hΔ hμ hμ' hj.le hj' hq (hq'.trans hh)

end
end V6.Weights
