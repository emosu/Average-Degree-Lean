import V6.JointWalkCover
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}
variable {δ : Fin D} {C H : Finset (Fin D)} {l n r b N : ℕ}
variable {X : Finset V} {h M : ℕ}
variable {g κ A₀ : ℝ} {wt : V → ℝ}
set_option maxHeartbeats 1600000

theorem walk_point (f : Frame G P x y) (room : Room P x I R fixed l b r n)
    (sup : ∀ c ∈ C, Supply P x y c R fixed j n r)
    (p : Plan P x y e fixed I l X)
    (hg : 0 ≤ g) (hk : 0 ≤ κ) (ha : 0 ≤ A₀)
    (hw : ∀ t, wt t ≤ g * L₀ G D t) (hw' : ∀ t, wt t ≤ κ * L₀ G D t + A₀)
    (v : V) (hv : v ∈ primed G P x y e fixed I l) (t : V) (ht : t ∈ (G.N v).erase x) :
    wt t ≤ g*(unc P x t C R).card +
      (∑ c, if P.edge v t c ∧ regular P x y v fixed I l c then
        min (g*(counts P x t e R fixed (p.H v c) C).card) (2/3*κ*D+A₀) else 0) +
      g*((if ∃ i ∈ dropColors P x e fixed, P.edge v t i then L₀ G D t else 0) +
          nonLocal G P x y e fixed I l v t + p.atEnd v t) := by
  obtain ⟨tx,adj⟩ := mem_erase.mp ht
  obtain ⟨a,xv⟩ := primed_edge hv
  have vx : v ≠ x := fun eq => P.loop (eq ▸ xv)
  obtain ⟨c,vt⟩ := ((f.E v t).mpr (mem_N.mp adj)).resolve_right
    (fun q => q.elim (fun r => vx r.1) (fun r => tx r.1))
  have off : ∀ i ∈ (univ : Finset (Fin D)), i ≠ c → ¬ P.edge v t i :=
    fun i _ ne hi => ne (P.uniq hi vt)
  have atEq : p.atEnd v t = ((P.missing t ∩ p.omit v c).card:ℝ) := by
    unfold Plan.atEnd
    rw [sum_eq_single_of_mem c (mem_univ c) (fun i hi ne => if_neg (off i hi ne)), if_pos vt]
  rw [sum_eq_single_of_mem c (mem_univ c)
    (fun i hi ne => if_neg (fun q => off i hi ne q.1)),atEq]
  simp only [vt,true_and]
  have np := nonLocal_nonneg G P x y e fixed I l v t
  have wp : 0 ≤ 2/3*κ*D+A₀ := by positivity
  have rp : 0 ≤ (if regular P x y v fixed I l c then
        min (g*(counts P x t e R fixed (p.H v c) C).card) (2/3*κ*D+A₀) else 0) :=
    ite_nonneg (le_min (by positivity) wp) le_rfl
  by_cases dropped : ∃ i ∈ dropColors P x e fixed, P.edge v t i
  · rw [if_pos dropped]
    refine (hw t).trans (le_add_of_nonneg_of_le (add_nonneg (by positivity) rp) ?_)
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right np).trans
      (le_add_of_nonneg_right (by positivity))) hg
  rw [if_neg dropped, zero_add]
  have gone : c ∉ dropColors P x e fixed := fun hc => dropped ⟨c,hc,vt⟩
  by_cases hnl : nonLocal G P x y e fixed I l v t = L₀ G D t
  · rw [hnl, mul_add]
    exact le_add_of_nonneg_of_le (add_nonneg (by positivity) rp)
      ((hw t).trans (le_add_of_nonneg_right (by positivity)))
  have hc := cover_terminal f room sup p hv tx vt gone hnl
  have ub := (hw t).trans (mul_le_mul_of_nonneg_left
    ((show L₀ G D t ≤ (G.p D t:ℝ) from min_le_left _ _).trans (Nat.cast_le.mpr hc)) hg)
  have nb := mul_nonneg hg np
  split_ifs with reg
  · rw [if_pos reg] at ub
    push_cast at ub
    rw [add_right_comm,add_min]
    apply le_min
    · linarith
    · have hcap := (hw' t).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (show L₀ G D t ≤ 2*(D:ℝ)/3 from min_le_right _ _) hk) _)
      exact (show wt t ≤ 2/3*κ*D+A₀ by linarith).trans (le_add_of_nonneg_left (by positivity))
  · rw [if_neg reg] at ub
    push_cast at ub
    linarith

end
end V6.Joint
