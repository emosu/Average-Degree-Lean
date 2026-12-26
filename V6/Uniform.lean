import V6.ExactDest
import V6.FanBounds

/-!
Lemma 4.4. On an arbitrary critical graph each choice satisfies the cap
simultaneously against all roots. At a vertex of deficiency at most 11
the root term has coefficient zero. In the formula for D_w any natural
number n can represent the truncated deficiency at a maximizer of w.
-/
namespace V6.Graph
open V6.Uniform
variable {V : Type} [Fintype V] {Δ : ℕ} {G : Graph V}

theorem Critical.normalized (h : G.Critical Δ) (hΔ : 36 ≤ Δ) (x : V) :
    Vertex (Δ:ℝ) (G.p Δ x) ((G.deg x:ℝ)/Δ) := by
  have hd : (36:ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hp : 0 < (Δ:ℝ) := by linarith
  obtain ⟨y,hy⟩ := h.neighbor x
  have hxy := h.val_degree (G.symm hy)
  have hx : 2 ≤ G.deg x := by omega
  have hd₀ : (Δ:ℝ)*((G.deg x:ℝ)/Δ) = G.deg x := mul_div_cancel₀ _ hp.ne'
  refine ⟨hd,?_,?_,?_⟩
  · unfold p
    rw [Nat.cast_sub (h.cap x),mul_sub,mul_one,hd₀]
  · rw [hd₀]
    exact_mod_cast hx
  · rw [hd₀]
    rcases eq_or_lt_of_le hx with he|he
    · left; exact_mod_cast he.symm
    · right; exact_mod_cast (show 3 ≤ G.deg x by omega)

/-- Appendix A with the vertex comparison, both cap inequalities and
the mark target. -/
theorem Critical.lemma_4_4 (hG : G.Critical Δ) (hΔ : 36 ≤ Δ) :
    Bu 0 < 0 ∧
    ∀ x : V, let m := G.p Δ x
             let s := (G.deg x : ℝ)/Δ
             (12 ≤ m → 0 ≤ lam m s ∧ lam m s ≤ 1 ∧ 0 < v s ∧ v s ≤ 11/12 ∧
               11*(1/(Δ:ℝ)) ≤ V6.Uniform.cap s ∧ V6.Uniform.cap s ≤ 2/3 ∧
               4/11 ≤ v s*(1-5*(1/(Δ:ℝ))) ∧
               ∀ y : V, 12 ≤ G.p Δ y →
                 pair s ((G.deg y:ℝ)/Δ) * ell Δ (G.p Δ y) ≤ V6.Uniform.cap s * (Δ:ℝ)-11) ∧
             (s ≤ 1/3 → 1-s ≤ 2*(1/2)*(29/10-(11/12)*JM m s (1/(m:ℝ))) -
               (1/2)^2*L s (1/(m:ℝ))) ∧
             ∀ (n : ℕ) (q : ℝ), 1/(Δ:ℝ) ≤ q → q ≤ s-1/(Δ:ℝ) →
               Bu m < bm m s + ell Δ m *
                 (Pw Δ m n s q + Q m s (1/(m:ℝ)) q (V6.Uniform.cap s) (T₂ (m-1))) +
                 max ((Δ:ℝ)-3*((Δ:ℝ)*s)) 0*(1-s) := by
  refine ⟨by norm_num [Bu,W],?_⟩
  intro x m s
  have hx : Vertex Δ m s := hG.normalized hΔ x
  refine ⟨?_, hx.mark, fun n q hq hq' => hx.compare_exact n q hq hq'⟩
  intro hm
  obtain ⟨hl,hl',hv,hv',ha,ha',hc⟩ :=
    root_weights m s (1/(Δ:ℝ)) (one_div_pos.mpr hx.pos)
      ((div_le_iff₀ hx.pos).mpr (by linarith [hx.large])) hx.s_pos (hx.s_upper hm)
  exact ⟨hl,hl',hv,hv',ha,ha',hc,fun y hy => hx.cap_all hm (hG.normalized hΔ y) hy⟩

end V6.Graph
