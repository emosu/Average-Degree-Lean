import V6.L10
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Identify the sum over all four types with the actual mean number of
walks in the mark-square bound. All incidences are counted in the initial
graph, including w = y. The unique missing edge cannot be either step. -/
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a b c i j : Fin D} {Q : Space P x y} {r : Tag V D}

private def boxes (G : Graph V) (P : Color V D) (x y t : V) :
    Finset (Σ _ : Space P x y, Σ _ : V, V) :=
  univ.sigma fun Q : Space P x y => (Q.val.marks x y).sigma fun z => G.N z ∩ G.N t

omit [Fintype V] in
private theorem present {u v : V} (h : Frame G P x y) (xu : x ≠ u) (yu : y ≠ u)
    (g : G.adj u v) : P.adj u v := by
  rcases (h.E _ _).mpr g with a | a | a
  · exact a
  · exact (xu a.1.symm).elim
  · exact (yu a.2.symm).elim

private theorem rows_card (h : AtT G P x y e t) :
    (rows P x y t (fun _ => True)).card = (boxes G P x y t).card := by
  apply card_bij (fun o _ => ⟨o.1,o.2.z,o.2.w⟩)
  · rintro ⟨Q,r⟩ hr
    have l : Line Q t r := (mem_rows.mp hr).1
    exact mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨l.mark,mem_inter.mpr
      ⟨mem_N.mpr ((h.sample Q).edge l.zw),mem_N.mpr (G.symm ((h.sample Q).edge l.wt))⟩⟩⟩
  · rintro ⟨Q,r⟩ hr ⟨R,s⟩ hs eq
    have eqQ : Q = R := congrArg Sigma.fst eq
    have eqz : r.z = s.z := congrArg (fun p => p.2.1) eq
    have eqw : r.w = s.w := congrArg (fun p => p.2.2) eq
    subst R
    have l : Line Q t r := (mem_rows.mp hr).1
    have g : Line Q t s := (mem_rows.mp hs).1
    exact Prod.ext rfl (l.ext g eqz eqw)
  · rintro ⟨Q,z,w⟩ hz
    obtain ⟨mh,mw⟩ := mem_sigma.mp (mem_sigma.mp hz).2
    obtain ⟨a,ha,ea⟩ := (mem_filter.mp mh).2
    have ez : Q.val.edge y z a := ea
    have xz : x ≠ z := by rintro rfl; exact (h.sample Q).B.empty ⟨_,Q.val.symm ez⟩
    have yz : y ≠ z := adj_ne ⟨_,ez⟩
    obtain ⟨zw,tw⟩ := mem_inter.mp mw
    obtain ⟨b,eb⟩ := present (h.sample Q) xz yz (mem_N.mp zw)
    obtain ⟨c,ec⟩ := present (h.sample Q) h.xt h.ty.symm (mem_N.mp tw)
    exact ⟨(Q,⟨z,w,a,b,c⟩),mem_rows.mpr ⟨⟨mem_missing.mpr ((Q.property.2.1 _).mp ha),
      ez,eb,Q.val.symm ec⟩,trivial⟩,rfl⟩

theorem four_types (P : Color V D) (x y : V) (e : Fin D) (t : V) :
    (N11 P x y e t).card + (N10 P x y e t).card + (N01 P x y e t).card +
      (N00 P x y e t).card = (rows P x y t (fun _ => True)).card := by
  have a := split_count (P := P) (x := x) (y := y)
    (fun o => o.2.c ∈ pal P x e) t (fun _ => True)
  simp only [and_true] at a
  rw [add_right_comm (N11 P x y e t).card (N10 P x y e t).card (N01 P x y e t).card,add_assoc]
  unfold N11 N10 N01 N00
  rw [split_count (fun o => o.2.b ∈ pal P x e),split_count (fun o => o.2.b ∈ pal P x e)]
  exact a

theorem count_eq (h : AtT G P x y e t) :
    LowSquare.count G P x y t =
    (((N11 P x y e t).card + (N10 P x y e t).card + (N01 P x y e t).card +
      (N00 P x y e t).card : ℕ) : ℝ) / Fintype.card (Space P x y) := by
  rw [four_types,rows_card h]
  simp only [LowSquare.count,Loss.mean,boxes,card_sigma,Nat.cast_sum]

end
end V6.LCount
