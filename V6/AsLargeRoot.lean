import V6.AsThreshold
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint FailWalk DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n k N M : ℕ} {P : Color V D} {G : Graph V}
    {x y t : V} {e : Fin D} {A I : Finset (Fin D)} {ε : ℝ}
open FailWalk.Batch
variable {b : Bool} {r : ℝ}


theorem large_row (r : Conditions D M ε) (h : G.Critical D) (f : Frame G P x y)
    (he : P.miss y e) (c : Choice G D x ε) (hx : x ∈ roots G D) (big : M < G.p D x) :
    ∃ F τ : V → ℝ, RowBound G D M x y c F τ := by
  have hd : 20 ≤ D := by have := r.hd; omega
  have sz := Joint.start_card h f
  have sound := r.large (P.missing x).card (by omega)
  obtain ⟨n,nn,_,nl,drop⟩ := Large.choose P x y e (P.missing x) sound.1
  obtain ⟨d,m,high,low,u⟩ := r.joint
  have evt := Large.joint u high h f he (by omega) nl
  have cmp := c.compare_mean h f evt
  have eq : rate P x y e false (P.missing x) (n+1) = Large.dest P x y e (P.missing x) n := by
    simp [rate,spot,candidates,Large.dest,space_A]
  have qr : rate P x y e false (P.missing x) (n+1) ≤ c.q + slack G D M ε x := by
    rw [eq,Large.dest_primed G rfl,slack,if_neg (not_le.mpr big),add_zero]
    exact cmp.trans (add_le_add le_rfl (by linarith only [r.ep]))
  have w := Asym.load_bounds h hd r.hm r.lim hx
  have a := tax_bounds h hx M
  have b := Large.failure_bound (L:=load G D M x) h f he sound nn drop
    (fun t => (w t).1) (fun t => (w t).2.1)
    ((w x).2.2.trans (mul_le_mul_of_nonneg_right (alpha_bounds G D M x).2 (Nat.cast_nonneg _)))
    a.1 a.2
  have paid : mean (fun q => ∑ z ∈ setZ P x y e false (P.missing x) (n+1) q,
      tab G D M x z) / D ≤ billAt G D M x (rate P x y e false (P.missing x) (n+1)) + ε := by
    rw [billAt,if_neg (not_le.mpr big),eq]
    exact b
  have hc : correction P x false ≤ ε := by simpa [correction] using r.ep.le
  exact ⟨_,_,active_row h hx c r.ep.le (freq_bounds _ _ _ _ _ _ _)
    (freq_total f e false (P.missing x) (n+1)) (by simp [correction]) hc qr
    (gain_test h hx f r.ep.le hc paid)⟩

theorem fixed_paid (r : Conditions D M ε) (h : G.Critical D) (f : Frame G P x y)
    (he : P.miss y e) (hx : x ∈ roots G D) (hm : G.p D x ≤ M) (good : Tp G D y ≤ Real.log D) :
    ∃ I ⊆ P.missing x, (P.missing x \ I).card = 3 ∧ ∃ n : ℕ, ((n+1:ℕ):ℝ) ≤ Real.log D ∧
      mean (fun q => ∑ z ∈ setZ P x y e true I (n+1) q, tab G D M x z) / D ≤
        billAt G D M x (rate P x y e true I (n+1)) + ε := by
  have hd : 20 ≤ D := by have := r.hd; omega
  have sz := Joint.start_card h f
  have m := mem_roots.mp hx
  obtain ⟨I,si,ci⟩ := exists_subset_card_eq
    (show G.p D x - 2 ≤ (P.missing x).card by omega)
  have rem : (P.missing x \ I).card = 3 := by have := card_sdiff_add_card_eq_card si; omega
  obtain ⟨_,⟨n,_,hi,drop⟩,paid⟩ := r.fixed (P.missing x).card (by omega) (I:=I) h f he rfl si rem (by omega) good
  have lg : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))
  refine ⟨I,si,rem,n,(Nat.cast_le.mpr hi).trans (Nat.floor_le lg),?_⟩
  have w := Asym.load_bounds h hd r.hm r.lim hx
  have cap (t) : load G D M x t ≤ 1/6*D := by
    simpa only [alpha,if_pos hm] using (w t).2.2
  have p := paid n drop (1/6) _ (price (tax (v G D M x))) (by norm_num) (by norm_num)
    (fun t => (w t).1) (fun t => (w t).2.1) cap (price_le (tax_bounds h hx M).2)
  have eq : rate P x y e true I (n+1) = qRate P x y e (P.missing x) I n := by
    simp only [rate,spot,candidates,qRate,fixedZ,space_A]
  have eq' : param I = Weights.tOf (G.p D x) := by
    rw [param,ci,Nat.cast_sub (by omega),Weights.tOf]
    push_cast
    ring
  rw [billAt,if_pos hm,eq,← eq']
  exact p

end
end V6.Asym