import V6.JointAbsences
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}
variable {δ : Fin D} {C H : Finset (Fin D)} {l n r b N : ℕ}
variable {X : Finset V} {h M : ℕ}

theorem first_fixed (h : G.Critical D) (f : Frame G P x y) (e : Fin D)
    (a : Room P x I R true l b r n)
    (sup : ∀ c ∈ C, Supply P x y c R true j n r) :
    atCost G P x y e true I l + C.card ≤ (G.deg x:ℝ) + firstError G P x y e true I l := by
  let X := primed G P x y e true I l
  let U (v : V) := regularAbs P x y v true I l C
  let Z (v : V) := P.missing v ∩ insert e (P.missing x)
  let N := nonAbs G P x y e I l
  let F (v : V) := univ.filter fun c => (v,c) ∈ N
  have per (v) (hv : v ∈ X) : (G.p D v:ℝ) ≤ (U v).card + (Z v).card + ((F v).card:ℝ) := by
    have sub : P.missing v ⊆ (U v ∪ Z v) ∪ F v := by
      intro c hc
      have mc := mem_missing.mp hc
      by_cases ce : c ∈ insert e (P.missing x)
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hc,ce⟩))
      rw [mem_insert,not_or] at ce
      by_cases rr : regular P x y v true I l c
      · exact mem_union_left _ (mem_union_left _ (regular_exclusion h f a sup (primed_adj hv) mc ce.2 rr))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
        ⟨mem_univ _,hv,ce.1,ce.2,rr,mc⟩⟩)
    have eq := (deficit f v).trans ((card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)))
    exact_mod_cast eq
  have nf : (∑ v ∈ X, ((F v).card:ℝ)) ≤ N.card := by
    rw [← Nat.cast_sum,← card_sigma]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun p => (p.1,p.2))
    · exact fun p hp => (mem_filter.mp (mem_sigma.mp hp).2).2
    · rintro ⟨v,c⟩ _ ⟨w,d⟩ _ hh
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl,rfl⟩ := hh
      rfl
  have u := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib] at u
  have q : (∑ v ∈ X, ((U v).card:ℝ)) + C.card ≤ (G.deg x:ℝ) := regular_bound h f a sup e
  change (∑ v ∈ X, (G.p D v:ℝ)) + C.card ≤
    (G.deg x:ℝ) + ((∑ v ∈ X, ((Z v).card:ℝ)) + N.card)
  linarith only [nf,u,q]

theorem first_inequality (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (a : Room P x I R fixed l b r n) (hi : fixed = false → I = P.missing x)
    (sup : ∀ c ∈ C, Supply P x y c R fixed j n r) :
    let d := (G.deg x:ℝ)
    atCost G P x y e fixed I l / d ≤
      1 - C.card/d + firstError G P x y e fixed I l/d := by
  intro d
  have dp : 0 < d := Nat.cast_pos.mpr (h.deg_pos x)
  have r₁ : atCost G P x y e fixed I l + C.card ≤ d + firstError G P x y e fixed I l := by
    cases fixed
    · cases hi rfl; exact first_unbounded h f he a sup
    · exact first_fixed h f e a sup
  rw [div_le_iff₀ dp,add_mul,sub_mul,one_mul, div_mul_cancel₀ _ dp.ne',
    div_mul_cancel₀ _ dp.ne']
  linarith

end
end V6.Joint
