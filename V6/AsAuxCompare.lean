import V6.AsThreshold

/-! A fixed choice of the reserve already satisfies the required
mean comparison at every good neighbor. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ} {x y z : V}
    {P : Color V D} {e : Fin D} {I : Finset (Fin D)} {ε : ℝ}

variable {M l : ℕ}

theorem fixed_compare (r : Conditions D M ε) (h : G.Critical D) (f : Frame G P x y)
    (he : P.miss y e) (c : Choice G D x ε) (hm : G.p D x ≤ M)
    (good : Tp G D y ≤ Real.log D) (sub : I ⊆ P.missing x)
    (rem : (P.missing x \ I).card = 3) (hl : (l:ℝ) ≤ Real.log D) :
    mean (fun Q : Space P x y => spot D (candidates Q.val x y e true I l)) ≤
      c.q + slack G D M ε x := by
  obtain ⟨D₀,m₀,hd,_,u⟩ := r.joint
  have here : ActiveEvent G P x y e true I l 24 ε :=
    u (R:=P.missing x \ I) hd h f he hl
      (fun _ => ⟨good,rfl,sub,rem,(Nat.cast_le.mpr hm).trans r.high⟩) (by simp)
  have cap : (P.missing x).card ≤ M+1 := by rw [start_card h f]; omega
  exact fixed_spot c h f (le_trans (by decide) r.hd) good hm (r.prices _ cap) here

end
end V6.Asym
