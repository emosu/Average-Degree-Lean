import V6.LTotal
import V6.LBridge
import V6.LSquareFinish
import V6.LowTailSum

/-! Both bounds of Lemma 3.5 on the original sample spaces.
The universal error constant below is 1600. -/
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a b c i j : Fin D} {Q : Space P x y} {r : Tag V D} {o : Obs P x y}

open LowSquare
set_option maxHeartbeats 2500000
variable {T : Finset V}

def massRow (G : Graph V) (P : Color V D) (x y : V) (T : Finset V) :=
  g G D x + (∑ t ∈ T, 2 * LowCoef.F ((G.deg x:ℝ)/D) ((G.deg t:ℝ)/D) *
    count G P x y t) / ((G.deg x:ℝ)*f G D x)

theorem lowrow (h : Setup G P x y e) (nx : x ∉ T)
    (small : ∀ t ∈ T, 3 * G.deg t < D) :
    massRow G P x y T ≤ LowTail.L ((G.deg x:ℝ)/D) D ∧
    massRow G P x y T ≤ LowTail.Lstar ((G.deg x:ℝ)/D) + 1600/Real.sqrt D := by
  have aT (t) (ht : t ∈ T) : AtT G P x y e t :=
    ⟨h,fun eq => nx (eq.symm ▸ ht),small t ht⟩
  let N := fun t => avgN P x y (N11 P x y e t).card
  let C := fun t => avgN P x y (Cset P x y e t).card
  let E := fun t => avgN P x y (Eset P x y e t).card
  let I := fun t => avgN P x y (Iset P x y e t).card
  let v := fun t => (G.deg t:ℝ)/D
  have hd : (2:ℝ) ≤ G.deg x := by exact_mod_cast h.min
  have hr : 0 < (G.deg x:ℝ)/D := div_pos (lt_of_lt_of_le (by norm_num) hd) h.big
  have hs : (G.deg x:ℝ)/D < 1/3 := by
    have u : 3 * (G.deg x:ℝ) < D := by exact_mod_cast h.low
    rw [div_lt_iff₀ h.big]
    linarith
  have hf : f G D x = (D:ℝ) - G.deg x + 1 := by
    rw [f,Nat.cast_add,Nat.cast_sub (h.crit.cap x),Nat.cast_one]
  have nT : ∑ t ∈ T, N t ≤ 5*f G D x := by
    have u := sum11 (T := T) h (fun t ht => ⟨(aT t ht).xt,small t ht⟩)
    have bound := avg_total P x y T (fun t => (N11 P x y e t).card) _ u
    rw [Nat.cast_mul,Nat.cast_ofNat] at bound
    exact bound
  have cT : ∑ t ∈ T, (C t + E t) ≤ ((G.deg x:ℝ)-2)*(f G D x+1) := by
    have u := CE_total h T nx small
    rw [Nat.mul_assoc] at u
    have bound := avg_total P x y T
      (fun t => (Cset P x y e t).card + (Eset P x y e t).card) _ u
    rw [Nat.cast_mul,Nat.cast_sub h.min,Nat.cast_ofNat,
      Nat.cast_add (D-G.deg x+1) 1,Nat.cast_one] at bound
    simp only [avgN_add] at bound
    exact bound
  have sum (t) (ht : t ∈ T) := (aT t ht).sum_bound
  have ident (t) (ht : t ∈ T) :
      count G P x y t = avgN P x y ((N11 P x y e t).card + (N10 P x y e t).card +
      (N01 P x y e t).card + (N00 P x y e t).card) := count_eq (aT t ht)
  constructor
  · refine LowTail.uniform_sum (T := T) (v := v) (N := N) (I := I) (C := C) (E := E)
      (S := count G P x y) h.big hd hr hs rfl hf nT cT (fun t ht => (aT t ht).ranges)
      (fun _ _ => avgN_nonneg _ _ _ _) (fun _ _ => avgN_nonneg _ _ _ _)
      (fun _ _ => avgN_nonneg _ _ _ _) ?_ (fun t ht => (aT t ht).i_bound)
    intro t ht; rw [ident t ht]; exact sum t ht
  · refine LowTail.large_sum (T := T) (v := v) (N := N) (I := I) (C := C)
      (S := count G P x y) h.big hd hr hs rfl hf nT (CI_total h nx small) (fun t ht => (aT t ht).ranges)
      (fun _ _ => avgN_nonneg _ _ _ _) (fun _ _ => avgN_nonneg _ _ _ _)
      (fun _ _ => avgN_nonneg _ _ _ _) ?_
    intro t ht; rw [ident t ht]; exact sum t ht

/-- Lemma 3.5 for any set of low-degree vertices, any independent
choice of the prescribed realizable missing sets and any multiplier. -/
theorem lemma_3_5 {π : V → V → Color V D} (h : G.Critical D) (hl : 34 ≤ D)
    (small : ∀ x ∈ T, 3 * G.deg x < D) (p : Realizes G T π) (c : ℝ) :
    (∑ z, (K₀ G T π c z)^2 ≤ c^2 * ∑ x ∈ T, f G D x * g G D x *
      LowTail.L ((G.deg x:ℝ)/D) D) ∧
    (∑ z, (K₀ G T π c z)^2 ≤ c^2 * ∑ x ∈ T, f G D x * g G D x *
      (LowTail.Lstar ((G.deg x:ℝ)/D) + 1600/Real.sqrt D)) := by
  have both (x) (hx : x ∈ T) (y) (hy : y ∈ G.N x) :
      massRow G (π x y) x y (T.erase x) ≤ LowTail.L ((G.deg x:ℝ)/D) D ∧
      massRow G (π x y) x y (T.erase x) ≤ LowTail.Lstar ((G.deg x:ℝ)/D) + 1600/Real.sqrt D := by
    have b := p x hx y hy
    obtain ⟨e,me⟩ := exists_miss_end b.B.empty ((b.deg y).le.trans (h.cap y))
    exact lowrow ⟨h,hl,small x hx,b,me⟩ (by simp) (fun t ht => small t (mem_of_mem_erase ht))
  exact ⟨aggregate (Λ := fun r => LowTail.L r D) h p small c
    (fun x hx y hy => (both x hx y hy).1),
    aggregate (Λ := fun r => LowTail.Lstar r + 1600/Real.sqrt D) h p small c
    (fun x hx y hy => (both x hx y hy).2)⟩


end
end V6.LCount
