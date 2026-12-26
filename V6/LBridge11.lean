import V6.LBasic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The type (1,1) count with all terminal vertices summed. A record
is sent to its coloring, its mark, and its ordered two-step path.
The record including all three labels is uniquely recovered. -/
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a b c i j : Fin D} {Q : Space P x y} {r : Tag V D}

omit [Fintype V] in
theorem sample_pal (Q : Space P x y) (e : Fin D) :
    pal P x e = insert e (Q.val.missing x) := by
  have eq : P.missing x = Q.val.missing x := by
    ext i
    rw [mem_missing,mem_missing,Q.property.2.1]
  unfold pal
  rw [eq]

private def oneEleven (G : Graph V) (P : Color V D) (x y : V) (e : Fin D) :
    Finset (Σ _ : Space P x y, Σ _ : V, V × V) :=
  univ.sigma fun Q : Space P x y => (Q.val.marks x y).sigma fun z =>
    Five.type11 G Q.val x z e

private theorem allEleven (h : Setup G P x y e) :
    (oneEleven G P x y e).card ≤
      Fintype.card (Space P x y) * (5 * (D - G.deg x + 1)) := by
  simp only [oneEleven,card_sigma]
  have m (Q : Space P x y) :=
    Five.low11 h.crit h.large h.low (h.sample Q) ((Q.property.2.2 e).mpr h.my)
  simpa only [sum_const,card_univ,smul_eq_mul] using
    (sum_le_sum (s := univ) (fun Q _ => m Q))

theorem sum11 {T : Finset V} (h : Setup G P x y e)
    (ht : ∀ t ∈ T, x ≠ t ∧ 3 * G.deg t < D) :
    ∑ t ∈ T, (N11 P x y e t).card ≤
      Fintype.card (Space P x y) * (5 * (D - G.deg x + 1)) := by
  rw [← card_sigma]
  refine le_trans ?_ (allEleven h)
  apply card_le_card_of_injOn (fun v : Σ _ : V, Obs P x y =>
    ⟨v.2.1,v.2.2.z,v.2.2.w,v.1⟩)
  · rintro ⟨t,Q,r⟩ hv
    obtain ⟨mt,hv⟩ := mem_sigma.mp hv
    obtain ⟨l,hb,hc⟩ := mem_rows.mp hv
    rw [sample_pal Q e] at hb hc
    exact mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨l.mark,mem_filter.mpr
      ⟨mem_univ _,(ht t mt).1,(ht t mt).2,⟨r.b,hb,l.zw⟩,r.c,hc,l.wt⟩⟩⟩
  · rintro ⟨t,Q,r⟩ hv ⟨u,R,s⟩ hw eq
    have eqQ : Q = R := congrArg Sigma.fst eq
    have eqz : r.z = s.z := congrArg (fun p => p.2.1) eq
    have eqw : r.w = s.w := congrArg (fun p => p.2.2.1) eq
    have eqt : t = u := congrArg (fun p => p.2.2.2) eq
    subst R u
    have l : Line Q t r := (mem_rows.mp (mem_sigma.mp hv).2).1
    have g : Line Q t s := (mem_rows.mp (mem_sigma.mp hw).2).1
    exact congrArg (fun d => (⟨t,Q,d⟩ : Σ _ : V, Obs P x y)) (l.ext g eqz eqw)

end
end V6.LCount
