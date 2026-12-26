import V6.ArmsBase

namespace V6.Arms
open Color Row
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {K : Finset (Fin D)}
  {x y z w v t u : V} {a b d c i j f : Fin D}

def Closed (P : Color V D) (i j : Fin D) (S : V → Prop) :=
  ∀ {r s}, P.pair i j r s → (S r ↔ S s)

theorem block4 [Fintype V] (ij : i ≠ j)
    (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
    (hx : P.miss x i ∨ P.miss x j) (hy : P.miss y i ∨ P.miss y j)
    (hz : P.miss z i ∨ P.miss z j) (hw : P.miss w i ∨ P.miss w j) :
    ∃ S : V → Prop, Closed P i j S ∧ S x ∧
      ((S y ∧ ¬S z ∧ ¬S w) ∨ (¬S y ∧ S z ∧ ¬S w) ∨ (¬S y ∧ ¬S z ∧ S w)) := by
  have cl (r) : Closed P i j (P.link i j r) := fun h => sameSide h
  by_cases h₁ : P.link i j x y
  · exact ⟨_,cl x,.refl,.inl ⟨h₁, Mask.exclude ij h₁ xy xz yz hx hy hz,
      Mask.exclude ij h₁ xy xw yw hx hy hw⟩⟩
  by_cases h₂ : P.link i j x z
  · exact ⟨_,cl x,.refl,.inr (.inl ⟨h₁,h₂,Mask.exclude ij h₂ xz xw zw hx hz hw⟩)⟩
  by_cases h₃ : P.link i j x w
  · exact ⟨_,cl x,.refl,.inr (.inr ⟨h₁,h₂,h₃⟩)⟩
  have add (r) : Closed P i j (fun a => P.link i j x a ∨ P.link i j r a) :=
    fun e => or_congr (sameSide e) (sameSide e)
  rcases triple ij yz yw zw hy hz hw with ⟨l,k⟩|⟨l,k⟩|⟨l,k⟩
  · exact ⟨_,add y,.inl .refl,.inl ⟨.inr .refl,not_or.mpr ⟨h₂,l⟩,not_or.mpr ⟨h₃,k⟩⟩⟩
  · exact ⟨_,add z,.inl .refl,.inr (.inl ⟨not_or.mpr ⟨h₁,l⟩,.inr .refl,not_or.mpr ⟨h₃,k⟩⟩)⟩
  · exact ⟨_,add w,.inl .refl,.inr (.inr ⟨not_or.mpr ⟨h₁,l⟩,not_or.mpr ⟨h₂,k⟩,.inr .refl⟩)⟩

variable {S : V → Prop} {H : Closed P i j S}

def tint (P : Color V D) (i j : Fin D) (S : V → Prop) (H : Closed P i j S) :=
  P.repaint i j S H

theorem Deny.paint (h : Deny K P x y z w v t u) (ki : i ∈ K) (kj : j ∈ K)
    (hc : Closed P i j S) : Deny K (tint P i j S hc) x y z w v t u := by
  have eq : ∀ r s, (tint P i j S hc).adj r s ↔ P.adj r s := fun _ _ => repaint_adj
  have keep : Keeps K P (tint P i j S hc) := by
    intro r s q hq
    have ni : q ≠ i := by rintro rfl; contradiction
    have nj : q ≠ j := by rintro rfl; contradiction
    simp [tint,repaint,Equiv.swap_apply_of_ne_of_ne ni nj]
  exact fun Q ha hk => h Q (fun r s => (ha r s).trans (eq r s)) (keep.trans hk)

theorem unchanged (m : P.miss x a) (l : a ≠ i) (r : a ≠ j) :
    (tint P i j S H).miss x a := by
  unfold tint
  rwa [repaint_miss, Equiv.swap_apply_of_ne_of_ne l r, ite_self]
theorem still (m : P.miss x a) (sx : ¬ S x) : (tint P i j S H).miss x a := by
  unfold tint; rwa [repaint_miss, if_neg sx]
theorem twice (m : P.miss x i) (n : P.miss x j) :
    (tint P i j S H).miss x i ∧ (tint P i j S H).miss x j := by
  by_cases h : S x <;> simp [tint,repaint_miss,h,m,n]
theorem switchI (m : P.miss x j) (sx : S x) : (tint P i j S H).miss x i := by
  unfold tint; rwa [repaint_miss,if_pos sx,Equiv.swap_apply_left]
theorem switchJ (m : P.miss x i) (sx : S x) : (tint P i j S H).miss x j := by
  unfold tint; rwa [repaint_miss,if_pos sx,Equiv.swap_apply_right]

end
end V6.Arms
