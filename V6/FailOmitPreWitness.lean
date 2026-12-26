import V6.FailOmitPreBase

/-! The coefficient in front of the number of seen witnesses. We use
the critical graph adjacency inequality with the true terminal weights. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)}
open FailSelect Row Row.Retain DCount.Initial
variable {z : V} {a e β g : Fin D} {l : ℕ} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R F : Finset (Fin D)} {S : Finset V} {W : V → Finset (Fin D)} {A : V → Fin D}

def coeff (fixed : Bool) (α : ℝ) : ℝ :=
  if fixed = true ∧ α ≤ 1/2 then α*(1-α) else 1/4

def removed (G : Graph V) (P : Color V D) (z : V) (F : Finset (Fin D)) (L : V → ℝ) :=
  ∑ w ∈ G.N z, if ∃ β ∈ F, P.edge z w β then ∑ t ∈ G.N w, L t else 0

theorem witness_row (h : G.Critical D) (lp : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ G.p D t) (lb : fixed = true → α ≤ 1/2 → ∀ t, L t ≤ α*D)
    (w : V) : (∑ t ∈ G.N w, L t) ≤ coeff fixed α * (D:ℝ)^2 := by
  have zero (v : V) (eq : G.deg v = D) : L v = 0 := by
    have p := cap v
    simp only [Graph.p,eq,tsub_self,Nat.cast_zero] at p
    exact p.antisymm (lp v)
  obtain ⟨v,_,m⟩ := h.max_neighbor L lp zero w
  have dv : (G.deg w:ℝ) ≤ D := Nat.cast_le.mpr (h.cap w)
  have cmp : (G.deg w:ℝ) - G.p D v - 1 ≤ D - L v := by linarith only [dv,cap v]
  refine (m.trans (mul_le_mul_of_nonneg_right cmp (lp v))).trans ?_
  unfold coeff
  split
  · next cond =>
      have le := lb cond.1 cond.2 v
      have half := mul_le_mul_of_nonneg_right cond.2 (Nat.cast_nonneg (α:=ℝ) D)
      have q := mul_nonneg (sub_nonneg.mpr le)
        (show 0 ≤ (D:ℝ)-α*D-L v by linarith only [le,half])
      linarith only [q]
  · linarith only [sq_nonneg ((D:ℝ)-2*L v)]

theorem witness_rows (h : G.Critical D) (lp : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ G.p D t) (lb : fixed = true → α ≤ 1/2 → ∀ t, L t ≤ α*D)
    (P : Color V D) (sz : ∀ z ∈ S, (W z).card ≤ 1) :
    (∑ z ∈ S, removed G P z (W z) L) ≤
      coeff fixed α * (D:ℝ)^2 * (P.seen S W).card := by
  have pre (z : V) (hz : z ∈ S) : removed G P z (W z) L ≤
      if ∃ β ∈ W z, P.sees z β then coeff fixed α * (D:ℝ)^2 else 0 := by
    unfold removed
    split
    · next a =>
        obtain ⟨β,hb,_⟩ := a
        have eq (w : V) : (∃ b ∈ W z, P.edge z w b) ↔ P.edge z w β := by
          refine ⟨?_, fun e => ⟨β,hb,e⟩⟩
          rintro ⟨b,bm,ev⟩
          exact card_le_one.mp (sz z hz) b bm β hb ▸ ev
        simp_rw [eq]
        have nn := (sum_nonneg (s := G.N z) (fun t _ => lp t)).trans (witness_row h lp cap lb z)
        exact Joint.row_edge_le P z β _ _ nn (fun w _ => witness_row h lp cap lb w)
    · next a =>
        exact le_of_eq (sum_eq_zero fun w _ => if_neg fun ex => by
          obtain ⟨b,bm,ev⟩ := ex
          exact a ⟨b,bm,w,ev⟩)
  have s := sum_le_sum pre
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm] at s
  exact s

end
end V6.FailOmit
