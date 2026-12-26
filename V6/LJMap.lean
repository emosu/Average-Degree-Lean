import V6.LBasic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sum

/-! The source and target of the β,i interchange for the inequality
on J. Rejected choices store the vertex w. If zw changes, the image
stores its old color β. Otherwise i is one of the colors seen at t. -/
namespace V6.LCount.JMap
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {Q : Space P x y} {a e b i : Fin D}

abbrev Test (P : Color V D) (x y : V) := Σ _ : Obs P x y, Fin D

def src (P : Color V D) (x y : V) (e : Fin D) (t : V) : Finset (Test P x y) :=
  (Jset P x y e t \ Iset P x y e t).sigma fun u =>
    (P.missing x ∩ u.1.val.missing t).erase u.2.a

abbrev Code (P : Color V D) (x y : V) :=
  (Space P x y × Fin D × Fin D) × V ⊕ ((Obs P x y × Fin D) ⊕ Test P x y)

def dest (G : Graph V) (P : Color V D) (x y : V) (e : Fin D) (t : V) :
    Finset (Code P x y) :=
  ((Cset P x y e t) ×ˢ G.N t).disjSum
    (((N11 P x y e t) ×ˢ (pal P x e)ᶜ).disjSum
      ((Iset P x y e t).sigma fun u => (u.1.val.missing t)ᶜ))

theorem src_card (h : AtT G P x y e t) :
    (D-G.deg x-G.deg t)*(Jset P x y e t \ Iset P x y e t).card ≤ (src P x y e t).card := by
  rw [src,card_sigma,Nat.mul_comm]
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro u _
  exact (Nat.sub_le_sub_right (h.many u.1) 1 |>.trans pred_card_le_card_erase :
    D-G.deg x-G.deg t+1-1 ≤ _)

theorem dest_card (h : AtT G P x y e t) :
    (dest G P x y e t).card =
    G.deg t*(Cset P x y e t).card +
    ((G.deg x-2)*(N11 P x y e t).card+G.deg t*(Iset P x y e t).card) := by
  rw [dest,card_disjSum,card_disjSum,card_product,card_product,h.out_card,card_sigma]
  simp_rw [h.other]
  rw [sum_const,smul_eq_mul,← Graph.deg]
  ac_rfl

def fresh (r : Tag V D) (b : Fin D) : Tag V D := {r with b := b}

def recovers (u : Test P x y) : Code P x y → Prop
  | .inl ((Q,b,i),w) => u.1.1 = Q ∧ u.1.2.b = b ∧ u.2 = i ∧ u.1.2.w = w
  | .inr (.inl ((R,r),b)) =>
    u.1.1.val = R.val.sweep x r.b b ∧ u.1.2 = fresh r b ∧ u.2 = r.b
  | .inr (.inr ⟨(R,r),i⟩) =>
    u.1.1.val = R.val.sweep x i r.b ∧ u.1.2 = r ∧ u.2 = i

theorem unique {u v : Test P x y} {s : Code P x y}
    (hu : u ∈ src P x y e t) (hv : v ∈ src P x y e t)
    (a : recovers u s) (b : recovers v s) : u = v := by
  rcases u with ⟨⟨Q,r⟩,i⟩
  rcases v with ⟨⟨R,k⟩,j⟩
  rcases s with ⟨⟨A,c,g⟩,w⟩ | (⟨⟨A,s⟩,c⟩ | ⟨⟨A,s⟩,c⟩)
  · simp only [recovers] at a b
    obtain ⟨rfl,rfl,rfl,rfl⟩ := a
    obtain ⟨rfl,bj,rfl,wj⟩ := b
    have l := (mem_rows.mp (mem_filter.mp (mem_sdiff.mp (mem_sigma.mp hu).1).1).1).1
    have m := (mem_rows.mp (mem_filter.mp (mem_sdiff.mp (mem_sigma.mp hv).1).1).1).1
    have zw := m.zw
    dsimp only at zw l m
    rw [wj,bj] at zw
    have zk := R.val.det (R.val.symm l.zw) (R.val.symm zw)
    rw [l.ext m zk wj.symm]
  · simp only [recovers] at a b
    have q : Q = R := Subtype.ext (a.1.trans b.1.symm)
    rw [q,a.2.1,b.2.1,a.2.2,b.2.2]
  · simp only [recovers] at a b
    have q : Q = R := Subtype.ext (a.1.trans b.1.symm)
    rw [q,a.2.1,b.2.1,a.2.2,b.2.2]

end
end V6.LCount.JMap
