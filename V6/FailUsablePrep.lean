import V6.FailUsable
import V6.DMixChoice

/-! Controlled palettes for the actual preparation and its full
two-sweep image. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l : ℕ} {P Q : Color V D} {x y z w t : V}
    {a e β g d i j : Fin D} {W B K : Finset (Fin D)}

omit [Fintype V] in
theorem post_off (P : Color V D) (x : V) (g d i j : Fin D) :
    Off P (Dispatch.post P x g d i j) x {g,d,i,j} := by
  let K : Finset (Fin D) := {g,d,i,j}
  have cv (c) (h : c ∈ K) : Off P (Row.convert P x d c) x K := by
    unfold Row.convert
    split
    · exact Off.identity _ _ _
    exact Off.sweep _ _ h (by simp [K])
  unfold Dispatch.post
  split
  · exact cv j (by simp [K])
  have one := Off.sweep (Row.convert P x d i) x (show i ∈ K by simp [K])
    (show g ∈ K by simp [K])
  have two := Off.sweep ((Row.convert P x d i).sweep x i g) x (show j ∈ K by simp [K])
    (show g ∈ K by simp [K])
  simpa only [union_idempotent,K,finish] using
    ((cv i (by simp [K])).join one).join two

omit [Fintype V] in
theorem imageRow_off (P : Color V D) (x : V) (β g d i j : Fin D) :
    Off P (imageRow P x β g d i j) x {β,g,d,i,j} := by
  let K : Finset (Fin D) := {β,g,d,i,j}
  let C := Dispatch.post P x g d i j
  have pre : Off P C x K := (post_off _ _ _ _ _ _).expand (subset_insert _ _)
  have one := Off.sweep C x (show j ∈ K by simp [K]) (show β ∈ K by simp [K])
  have two := Off.sweep (C.sweep x j β) x (show i ∈ K by simp [K]) (show β ∈ K by simp [K])
  simpa only [union_idempotent] using (pre.join one).join two

omit [Fintype V] in
theorem imageRow_missing (P : Color V D) (x : V) (β g d i j : Fin D) :
    (imageRow P x β g d i j).missing x = P.missing x :=
  off_missing (imageRow_off _ _ _ _ _ _ _)

theorem imageRow_card (P : Color V D) (x t : V) (β g d i j : Fin D) :
    ((imageRow P x β g d i j).missing t).card = (P.missing t).card := by
  rw [missing_card,missing_card]
  have eq : (imageRow P x β g d i j).adj t = P.adj t :=
    funext fun v => propext ((imageRow_off _ _ _ _ _ _ _).adj t v)
  rw [eq]

theorem Restored.prepared (r : Restored P x y z w t a e β g d i j W l)
    (yz : P.edge y z a)
    (wit : P.witness x y z a e false (P.missing x) (P.missing x) (l+1) W) :
    (Dispatch.post P x g d i j).edge z w β ∧
    (Dispatch.post P x g d i j).edge w t i ∧ (Dispatch.post P x g d i j).miss t j := by
  have gb : β ≠ g := fun h => r.term.zt
    (P.det (P.symm r.zw) (h.symm ▸ r.term.edge))
  have ex : β ∉ ({g,d,i,j} : Finset (Fin D)) := by
    intro h
    apply disjoint_left.mp r.free _ (mem_insert_self _ _)
    exact (mem_insert.mp ((mem_insert.mp h).resolve_left gb)).resolve_left r.db.symm
  refine ⟨((post_off P x g d i j).keep _ _ _ ex).mpr r.zw,?_⟩
  rcases r.draw.table r.term.xt.symm r.term.edge r.miss with hit|⟨go,lost⟩|test
  · exact (r.safe (.inl hit)).elim
  · have fi : i ∉ excluded P x a e false W :=
      fun h => disjoint_left.mp r.free (mem_insert_self _ _) (mem_insert_of_mem h)
    have ed := r.draw.on_edge r.term.edge r.miss
    rw [Dispatch.first,if_neg go] at ed
    exact (r.safe (.inr (.inl ⟨go,ed,prefix_of_witness yz wit r.draw.edge fi r.df,lost⟩))).elim
  by_cases gi : g ∈ P.missing x
  · have ed := r.draw.on_edge r.term.edge r.miss
    have ok := test.first.ok
    rw [Dispatch.first,if_pos gi] at ed ok
    rw [Dispatch.post,if_pos gi,r.draw.fixed_edge gi]
    exact ⟨ed,ok⟩
  rw [Dispatch.post,if_neg gi]
  rcases test.run with ⟨bad,_⟩|⟨_,bad,_⟩|⟨_,_,k,_,_,ne,eq,_,ed,ok⟩
  · exact (not_mem_empty _ bad).elim
  · exact (gi bad).elim
  rw [Dispatch.first,if_neg gi] at eq ed ok
  have jk : j = k := by
    have h : j ∈ ({i,k} : Finset (Fin D)) := eq ▸ (show j ∈ ({i,j} : Finset (Fin D)) by simp)
    simpa [r.draw.distinct] using h
  subst k
  exact ⟨ed,ok⟩

end
end V6.FailDraw
