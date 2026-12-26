import V6.UniYBase

/-! For each root we select a destination list attaining at least the
average linear revenue over neighbors and over the prescribed coloring
space. The deterministic choice is made before taking the square. -/
namespace V6.Uni.YProof
open Color Graph Graph.Chain Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z v : V}

def pay (G : Graph V) (D : ℕ) (w : V → ℝ) (C : Finset V) : ℝ :=
  (7/4)*(1/(D:ℝ))*C.card - (11/40)*((1/(D:ℝ))^2*through G w C)

private theorem pay_mean {α : Type} [Fintype α] (G : Graph V) (D : ℕ) (w : V → ℝ)
    (C : α → Finset V) :
    Loss.mean (fun a => pay G D w (C a)) =
      (7/4)*(1/(D:ℝ)*Loss.mean (fun a => ((C a).card:ℝ))) -
      (11/40)*((1/(D:ℝ))^2*Loss.mean (fun a => through G w (C a))) := by
  simp only [pay,Loss.mean,sum_sub_distrib,← mul_sum]
  ring

theorem attain (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (hx : x ∈ U) (root : 12 ≤ G.p D x) :
    ∃ (n : ℕ) (C : Finset V), C ⊆ G.N x ∧
      av G x (fun y => Uniform.Pw D (G.p D x) n (s G D x) (q r x y)) ≤
        2*mu G D x*pay G D (weight G D U x) C := by
  let w := weight G D U x
  obtain ⟨t,_,maxi⟩ := exists_max_image univ w (show (univ : Finset V).Nonempty from ⟨x,mem_univ _⟩)
  let n := if t ∈ U then G.p D t else 0
  have maxw : ∀ v, w v ≤ Uniform.weight D (lam G D x) n :=
    fun v => (maxi v (mem_univ _)).trans_eq (w_formula hd G U x t)
  obtain ⟨z,hz⟩ := h.neighbor x
  obtain ⟨y,hy,avg⟩ := average_attain (G.N x)
    (fun y => Uniform.Pw D (G.p D x) n (s G D x) (q r x y)) ⟨z,mem_N.mpr hz⟩
  let P := r.π x y
  let e := r.η x y
  let C := fun Q : Space P x y => longV Q.val x y e
  have f := r.frame x y hy
  have he := r.miss x y hy
  have dest : (1/(D:ℝ))^2 * Loss.mean (fun Q => through G w (C Q)) ≤
      Uniform.Dw D (G.p D x) n (s G D x) (q r x y) := by
    have a := lemma_4_1 h f he root w _ (fun v => (w_range hd G U x v).1) maxw
      (fun v => (w_range hd G U x v).2)
    have k := (base_sizes h f he).1
    have kk : ((r.π x y).missing x).card = G.p D x + 1 := by have := h.cap x; unfold Graph.p; omega
    have eq : w x = Uniform.weight D (lam G D x) (G.p D x) := by
      simpa only [if_pos hx] using w_formula hd G U x x
    rw [kk,eq] at a
    exact a.trans_eq (DCost_uniform D (G.deg x) (G.p D x) n (q r x y))
  obtain ⟨Q,_,hq⟩ := average_attain univ (fun Q : Space P x y => pay G D w (C Q))
    univ_nonempty
  rw [card_univ] at hq
  have q0 := (pay_mean G D w C).symm.le.trans hq
  have est : (7/4)*q r x y - (11/40)*Uniform.Dw D (G.p D x) n (s G D x) (q r x y)
      ≤ pay G D w (C Q) :=
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left dest (by norm_num : (0:ℝ) ≤ 11/40))).trans q0
  refine ⟨n,C Q,?_,avg.trans ?_⟩
  · intro v hv
    obtain ⟨i,ei,_⟩ := (mem_filter.mp hv).2
    exact mem_N.mpr ((f.E x v).mp (.inl ((Q.property.1 x v).mp ⟨i,ei⟩)))
  have pl := (lam_range G D x).1
  have hh := mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ 2*2*(11/40)*lam G D x)
  rw [Uniform.Pw,mu]
  change 4*(11/40)*lam G D x*_ ≤ 2*(2*(11/40)*lam G D x)*pay G D w (C Q)
  linarith only [hh]

end
end V6.Uni.YProof
