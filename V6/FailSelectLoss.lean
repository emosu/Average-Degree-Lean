import V6.FailSelectSweep

/-! Actual successful table runs up to the two last sweeps,
including both membership patterns for the last edge. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

variable {i j : Fin D} {S : Finset (Fin D)}

def LateLoss (P : Color V D) (x z w t : V) (β g d i : Fin D) (S : Finset (Fin D)) :=
  (g ∈ P.missing x ∧ S = {g,i} ∧ UnpaidLoss (convert P x d i) x z w t β g i) ∨
  (g ∉ P.missing x ∧ ∃ j ∈ P.missing x, j ≠ i ∧ S = {i,j} ∧
    UnpaidLoss (finish P x d i g j) x z w t β i j)

theorem Closed.loss_test (c : Closed P x y z w a e β R W Q)
    (s : Base P x y z w a e β fixed R W l)
    (t₀ : Terminal P x y z w t (excluded P x a e fixed W) g) (ng : g ∉ Q)
    (test : Test P x w t (restrictions (deny P x R W) Q a e β) {a,e} g d i S) :
    LateLoss P x z w t β g d i S := by
  have en := test.first
  rcases test.run with ⟨sp,_⟩|⟨gf,ga,eq⟩|⟨_,go,j,ja,jf,ji,eq,_,wt,mt⟩
  · have h : g ∈ excluded P x a e fixed W := by
      rcases mem_insert.mp sp with h|h
      · simp [excluded,h]
      · simp [excluded,mem_singleton.mp h]
    exact (t₀.free h).elim
  · refine .inl ⟨ga,eq,c.forced_loss s t₀ ng en.fresh gf en.free ga en.inside test.diff.symm
      (fun _ => by simp) (fun h => by simp [en.same h]) ?_ ?_ en.ok⟩
    · exact conversion_off en (by simp) (by simp)
    · have dg : d ≠ g := fun eq => en.absent ⟨w,eq.symm ▸ P.symm t₀.edge⟩
      unfold convert
      split
      · exact t₀.edge
      · exact (sweep_fixed test.diff.symm dg.symm).mpr t₀.edge
  · refine .inr ⟨go,j,ja,ji,eq,c.forced_loss s t₀ ng en.fresh en.free jf en.inside ja
      ji.symm (fun h => (go h).elim) (fun h => by simp [en.same h]) ?_ wt mt⟩
    let K : Finset (Fin D) := {g,d,i,j}
    have cv : Off P (convert P x d i) x K := conversion_off en (by simp [K]) (by simp [K])
    have p := Off.sweep (convert P x d i) x (show i ∈ K by simp [K]) (show g ∈ K by simp [K])
    have q := Off.sweep ((convert P x d i).sweep x i g) x (show j ∈ K by simp [K])
      (show g ∈ K by simp [K])
    simpa only [union_idempotent,K,finish] using ((cv.join p).join q)

theorem Selected.loss_test (sel : Selected P x y z w a e β fixed R W X Q)
    (s : Base P x y z w a e β fixed R W l)
    (hg : g ∈ retained P x y z w a e β fixed R W X) (ng : g ∉ Q)
    (test : Test P x w t (restrictions (deny P x R W) Q a e β) {a,e} g d i S) :
    LateLoss P x z w t β g d i S := by
  obtain ⟨v,_,vt,_⟩ := mem_retained.mp hg
  have eq := P.det vt.edge test.edge
  subst v
  exact (sel.closed s hg ng).loss_test s vt ng test

theorem Base.no_open_loss (s : Base P x y z w a e β fixed R W l)
    (no : ¬ ∃ B I O, opening P B x y z w a e R W I O)
    (t₀ : Terminal P x y z w t (excluded P x a e fixed W) g)
    (test : Test P x w t (restrictions (deny P x R W) ∅ a e β) {a,e} g d i S) :
    LateLoss P x z w t β g d i S :=
  (s.closed no).loss_test s t₀ (by simp) test

end
end V6.FailSelect
