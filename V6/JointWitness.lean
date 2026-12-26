import V6.JointIteration
import V6.JointEtaFixed
import V6.JointNonGraph
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}
variable {δ : Fin D} {C H : Finset (Fin D)} {l n r b N : ℕ}
variable {X : Finset V} {h M : ℕ}

/-- One common pair of successive layers chosen before any weights. -/
theorem step_index (d h : ℕ) (a : ℕ → ℕ) (hh : 0 < h) (cap : a h ≤ d) :
    ∃ j < h, h*a (j+1) ≤ h*a j + d := by
  by_contra! fail
  have step : ∀ i ≤ h, h*a 0 + i*(d+1) ≤ h*a i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hi' : i < h := hi
      have := fail i hi'
      have := ih hi'.le
      rw [Nat.succ_mul]
      omega
  have := step h le_rfl
  have := Nat.mul_le_mul_left h cap
  rw [Nat.mul_add, Nat.mul_one] at *
  omega

theorem primed_adj (hv : v ∈ primed G P x y e fixed I l) : P.adj x v := by
  obtain ⟨a,ev,_⟩ := candidate_iff.mp (mem_filter.mp (mem_filter.mp hv).1).1
  exact ⟨a,ev⟩

theorem outside_cap (hG : G.Critical D) (f : Frame G P x y)
    (sup : ∀ c ∈ C, Supply P x y c R fixed j n r) :
    C.card + 1 ≤ G.deg x := by
  have sub : C ⊆ (P.missing x)ᶜ := fun c hc => mem_compl.mpr (sup c hc).out
  have sz := card_le_card sub
  rw [card_compl,Fintype.card_fin,missing_card_start f.B.empty
    ((f.deg x).le.trans (hG.cap x)),f.deg] at sz
  have := hG.cap x
  have := hG.deg_pos x
  omega

theorem witness (hG : G.Critical D) (f : Frame G P x y)
    (a : Range P x I R fixed l b h M) (hh : 0 < h) (e : Fin D) :
    let X := primed G P x y e fixed I l
    ∃ j < h, let C := layer P x y e X I R fixed l M j
             let C' := layer P x y e X I R fixed l M (j+1)
             h*C'.card ≤ h*C.card + G.deg x ∧ C'.card + 1 ≤ G.deg x ∧
             (∀ c ∈ C, Supply P x y c R fixed j (bans h b j) (factor j)) ∧
             (∀ c ∈ C', Supply P x y c R fixed (j+1) (bans h b (j+1)) (factor (j+1))) := by
  intro X
  let F := layer P x y e X I R fixed l M
  have sub : ∀ v ∈ X, P.adj x v := fun _ hv => primed_adj hv
  have sup (j) (hj : j ≤ h) := layer_supply f.B a sub e hj
  have cap (j) (hj : j ≤ h) : (F j).card + 1 ≤ G.deg x := outside_cap hG f (sup j hj)
  obtain ⟨j,hj,hstep⟩ := step_index (G.deg x) h (fun i => (F i).card) hh
    (Nat.le_of_succ_le (cap h le_rfl))
  exact ⟨j,hj,hstep,cap (j+1) hj,sup j hj.le,sup (j+1) hj⟩

theorem valid_rooms (a : Room P x I R fixed l b r n) :
    0 < R.card ∧ (fixed = false → 3*(8+l) ≤ (P.missing x).card) := by
  cases fixed
  · obtain ⟨rfl,u⟩ := a.large rfl
    have cap : 8+l ≤ b := by simpa only [Bool.false_eq_true,if_false] using
      (Nat.le_of_add_right_le a.palettes)
    have hl := a.pos
    have p : 3*(8+l) ≤ r*(2*b+5) := Nat.mul_le_mul hl (by omega)
    exact ⟨by omega,fun _ => p.trans u⟩
  · exact ⟨by rw [(a.fixed_size rfl).2]; decide,by simp⟩

end
end V6.Joint
