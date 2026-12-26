import V6.JointLayer
import V6.JointPropNext
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}
variable {δ : Fin D} {C H : Finset (Fin D)} {l n r b N : ℕ}
variable {X : Finset V} {h M : ℕ}

def factor (j : ℕ) := 3*4^j
def bans (h b j : ℕ) := (h-j+2)*(b+h+12)

structure Range (P : Color V D) (x : V) (I R : Finset (Fin D))
    (fixed : Bool) (l b h M : ℕ) : Prop where
  sub : R ⊆ P.missing x
  fixed_size : fixed = true → R = P.missing x \ I ∧ R.card = 3
  large : fixed = false → R = P.missing x ∧ factor h*(2*b+5) ≤ R.card
  palettes : (if fixed then I.card else 8+l) + (11+2*l) ≤ b
  threshold : 2*factor h*(bans h b 0 + 6) ≤ M

theorem factor_mono (le : j ≤ h) : factor j ≤ factor h :=
  Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) le)
theorem factor_pos (j : ℕ) : 3 ≤ factor j := factor_mono (Nat.zero_le j)

theorem bans_mono (b h j : ℕ) : bans h b j ≤ bans h b 0 :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right (by omega) _)

theorem bans_lower (le : j ≤ h) (b : ℕ) : 2*b+j+10 ≤ bans h b j := by
  have k := Nat.mul_le_mul_right (b+h+12) (show 2 ≤ h-j+2 by omega)
  unfold bans
  omega

theorem bans_step (le : j+1 ≤ h) (b : ℕ) :
    b+bans h b (j+1)+j+12 ≤ bans h b j := by
  unfold bans
  conv_rhs => rw [show h-j+2 = (h-(j+1)+2)+1 by omega, Nat.add_mul (h-(j+1)+2) 1 _, one_mul]
  omega

omit [Fintype V] in
theorem Range.room (a : Range P x I R fixed l b h M) (le : j ≤ h) :
    Room P x I R fixed l b (factor j) (bans h b j) := by
  refine ⟨a.sub,a.fixed_size,fun f => ⟨(a.large f).1,?_⟩,
    factor_pos j,by have := bans_lower le b; omega,a.palettes⟩
  exact (Nat.mul_le_mul_right _ (factor_mono le)).trans (a.large f).2

theorem layer_supply (blank : P.Blank x y) (a : Range P x I R fixed l b h M)
    (sub : ∀ v ∈ X, P.adj x v) (e : Fin D) (le : j ≤ h) :
    ∀ c ∈ layer P x y e X I R fixed l M j,
      Supply P x y c R fixed j (bans h b j) (factor j) := by
  induction j with
  | zero => simp [layer]
  | succ j ih =>
    have lj : j ≤ h := by omega
    have sup := ih lj
    have rm := a.room lj
    intro c hc
    rw [layer] at hc
    obtain ⟨v,hv,t,tx,vt,H,m,ch,high⟩ := (mem_filter.mp hc).2
    let C := layer P x y e X I R fixed l M j
    let L := counts P x t e R fixed H C
    have big : 2*factor j*(bans h b (j+1)+6) < L.card :=
      lt_of_le_of_lt ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 (factor_mono lj))
        (Nat.add_le_add_right (bans_mono b h (j+1)) 6)).trans a.threshold) high
    obtain ⟨d,dl⟩ := card_pos.mp (show 0 < L.card by omega)
    have ty := count_not_y blank a.sub (fun c hc => (sup c hc).seen) dl
    have grow : factor (j+1) = 4*factor j := by unfold factor; rw [pow_succ]; ring
    rw [grow]
    exact supply_next (L := L) blank (sub v hv) rm m tx ty vt ch
      (filter_subset _ _) (disjoint_left.mpr fun _ u v => (mem_filter.mp v).2.2.1 u)
      (fun f _ h => (mem_filter.mp h).2.2.2.1 f)
      (fun _ h => counted_many rm sup tx h) big (bans_step le b)


end
end V6.Joint
