import V6.Claim51

/-! Section 5. Seven surviving labels provide two independent pairs for Claim 5.1. -/
namespace V6.Row.Retain
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P B : Color V D} {x w t : V}
  {F I O : Finset (Fin D)} {a e b g h d : Fin D} {L : Sites V}

def automatic (B : Color V D) (t : V) (I : Finset (Fin D)) (a e : Fin D) :=
  (insert e (insert a I)).filter (B.miss t)

def labels (P B : Color V D) (x w t : V) (F I O : Finset (Fin D)) (a e g : Fin D) :=
  automatic B t I a e ∪ univ.filter fun d =>
    Flexible P x w t (shield F I O a e) (insert e (insert a I)) g d 4

theorem automatic_card (B : Color V D) (t : V) (a e : Fin D) (hi : I.card ≤ 2) :
    (automatic B t I a e).card ≤ 4 :=
  (card_filter_le _ _).trans ((card_insert_le e _).trans
    (Nat.succ_le_succ ((card_insert_le a _).trans (Nat.succ_le_succ hi))))

theorem mem_labels :
    d ∈ labels P B x w t F I O a e g ↔
    (d ∈ insert e (insert a I) ∧ B.miss t d) ∨
    Flexible P x w t (shield F I O a e) (insert e (insert a I)) g d 4 := by
  simp [labels, automatic]

theorem extra_of_label (hd : d ∈ labels P B x w t F I O a e g)
    (dg : d ≠ g) (dh : d ≠ h) :
    Extra P B x w t (shield F I O a e) (insert e (insert a I)) g h d 4 :=
  (mem_labels.mp hd).imp_right fun f => ⟨f,dg,dh⟩

private theorem pick {S : Finset (Fin D)} (many : 7 ≤ S.card)
    (T : Finset (Fin D)) (small : T.card ≤ 6) : ∃ d ∈ S, d ∉ T := by
  apply not_subset.mp
  intro h
  have := card_le_card h
  omega

/-- Even if an edge color is special, either we have at least seven
choices at only one end, or the opening touches one of the edges. -/
theorem two_edges [Fintype V] (o : Opened P B L F I O a e b)
    (ed : RowPair P L I O g h) (hz : UniformWitness P L.x L.y a e F)
    (lt : 7 ≤ (labels P B L.x L.w L.t F I O a e g).card)
    (lu : 7 ≤ (labels P B L.x L.w L.u F I O a e h).card) : False := by
  obtain ⟨d,hd,dh⟩ := pick lt (insert h (automatic B L.t I a e))
    ((card_insert_le _ _).trans ((Nat.succ_le_succ
      (automatic_card B L.t a e o.stage.ic)).trans (by decide)))
  obtain ⟨f,hf,fd⟩ := pick lu (insert d (insert g (automatic B L.u I a e)))
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ (automatic_card B L.u a e o.stage.ic)))))
  obtain ⟨r,hr,rr⟩ := pick lt {g,h,d,f} (card_le_four.trans (by decide))
  obtain ⟨s,hs,ss⟩ := pick lu {h,g,d,f,r} (card_le_five.trans (by decide))
  simp only [mem_insert,mem_singleton,not_or] at dh fd rr ss
  have ft := (mem_labels.mp hd).resolve_left (fun p => dh.2 (mem_filter.mpr p))
  have fu := (mem_labels.mp hf).resolve_left (fun p => fd.2.2 (mem_filter.mpr p))
  refine claim_5_1 o ed hz ?_ dh.1 fd.2.1 ft (extra_of_label hr rr.1 rr.2.1)
    fu (extra_of_label hs ss.1 ss.2.1)
  refine ⟨Ne.symm rr.2.2.1, Ne.symm ss.2.2.2.1, disjoint_insert_left.mpr ⟨?_,?_⟩⟩
  · simp [Ne.symm fd.1, Ne.symm ss.2.2.1]
  · simp [Ne.symm rr.2.2.2, ss.2.2.2.2]

end
end V6.Row.Retain