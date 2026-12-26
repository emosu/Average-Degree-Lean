import V6.RetainUnpaidCore

/-! Section 5. A successful ordinary table test on an unpaid retained
edge has a loss in one of the two subsequent sweeps. -/
namespace V6.Row.Retain
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y z w t : V}
  {F Q S : Finset (Fin D)} {a e β g d i j : Fin D}

/-- An inside edge keeps g. The first conversion supplies the missing i. -/
theorem Selected.loss_in (s : Selected P x y z w a e β F Q)
    (r : Base P x y z w a e β F) (t₀ : Terminal P x y z w t F g)
    (hg : g ∈ retained P x y z w a e β F) (ng : g ∉ Q)
    (ga : g ∈ P.missing x) (en : Entry P x t (restrictions F Q a e β) d i) (ig : i ≠ g) :
    UnpaidLoss (convert P x d i) x z w t β g i := by
  have dg : d ≠ g := by
    rintro rfl
    exact en.absent ⟨_,P.symm t₀.edge⟩
  refine s.post_loss r t₀ hg ng en.fresh (s.fresh_g r t₀ hg ng) en.free ga en.inside
    ig.symm (fun _ => by simp) (fun h => by simp [en.same h]) ?_ ?_ en.ok
  · exact conversion_off en (by simp) (by simp)
  · unfold convert
    split
    · exact t₀.edge
    · exact (sweep_fixed ig.symm dg.symm).mpr t₀.edge

/-- An outside edge takes i and the second free choice supplies j. -/
theorem Selected.loss_out (s : Selected P x y z w a e β F Q)
    (r : Base P x y z w a e β F) (t₀ : Terminal P x y z w t F g)
    (hg : g ∈ retained P x y z w a e β F) (ng : g ∉ Q)
    (go : g ∉ P.missing x) (en : Entry P x t (restrictions F Q a e β) d i)
    (ja : j ∈ P.missing x) (jf : j ∉ restrictions F Q a e β) (ji : j ≠ i)
    (wt : (finish P x d i g j).edge w t i) (mt : (finish P x d i g j).miss t j) :
    UnpaidLoss (finish P x d i g j) x z w t β i j := by
  refine s.post_loss r t₀ hg ng en.fresh en.free jf en.inside ja ji.symm
    (fun h => (go h).elim) (fun h => by simp [en.same h]) ?_ wt mt
  let K : Finset (Fin D) := {g,d,i,j}
  have cv : Off P (convert P x d i) x K := conversion_off en (by simp [K]) (by simp [K])
  have p := Off.sweep (convert P x d i) x (show i ∈ K by simp [K]) (show g ∈ K by simp [K])
  have q := Off.sweep ((convert P x d i).sweep x i g) x (show j ∈ K by simp [K])
    (show g ∈ K by simp [K])
  simpa only [union_idempotent,K,finish] using ((cv.join p).join q)

/-- The two output labels and the post-table coloring in the two membership
patterns. Both outcomes have a first or second loss in precisely that coloring. -/
theorem Selected.loss_test (s : Selected P x y z w a e β F Q)
    (r : Base P x y z w a e β F) (t₀ : Terminal P x y z w t F g)
    (hg : g ∈ retained P x y z w a e β F) (ng : g ∉ Q)
    (test : Test P x w t (restrictions F Q a e β) {a,e} g d i S) :
    (g ∈ P.missing x ∧ S = {g,i} ∧ UnpaidLoss (convert P x d i) x z w t β g i) ∨
    (g ∉ P.missing x ∧ ∃ j ∈ P.missing x, j ∉ restrictions F Q a e β ∧ j ≠ i ∧
      S = {i,j} ∧ UnpaidLoss (finish P x d i g j) x z w t β i j) := by
  rcases test.run with ⟨sp,_⟩|⟨_,ga,eq⟩|⟨_,go,j,ja,jf,ji,eq,_,wt,mt⟩
  · have ⟨ga,ge⟩ := s.ordinary g hg ng
    simp [ga,ge] at sp
  · exact .inl ⟨ga,eq,s.loss_in r t₀ hg ng ga test.first test.diff⟩
  · exact .inr ⟨go,j,ja,jf,ji,eq,s.loss_out r t₀ hg ng go test.first ja jf ji wt mt⟩

/-- For outside g the priority rule removes every extra restriction on
an inside draw. Only the original protected set needs to be avoided. -/
theorem Selected.fresh_out (s : Selected P x y z w a e β F Q)
    (hg : g ∈ retained P x y z w a e β F) (ng : g ∉ Q)
    (go : g ∉ P.missing x) (ia : i ∈ P.missing x) (fi : i ∉ protectedSet F a e) :
    i ∉ restrictions F Q a e β := by
  intro m
  rcases mem_insert.mp m with eq|m
  · exact (s.beta_out hg ng).2 (eq ▸ ia)
  have iq := (mem_union.mp m).resolve_left fi
  rcases s.priority _ hg ng go _ iq ia with rfl|rfl <;> exact fi (by simp [protectedSet])

/-- For inside g and d there is no free draw. In particular a discarded
ordinary test with at most six extra bans cannot have two inside labels. -/
theorem Blocked.not_both (b : Blocked P x w t F a e g d S) (wt : P.edge w t g)
    (gf : g ∉ protectedSet F a e) (md : P.miss t d) (df : d ∉ protectedSet F a e)
    (ga : g ∈ P.missing x) : d ∉ P.missing x := by
  intro da
  have dg : d ≠ g := by rintro rfl; exact md ⟨_,P.symm wt⟩
  have en : Entry P x t (protectedSet F a e) d d :=
    ⟨md,df,da,df,fun _ => rfl,by simpa [convert,da] using md⟩
  exact b.hit d {g,d} ⟨wt,en,dg,.inr (.inl ⟨gf,ga,rfl⟩)⟩ (by simp [b.freeG,b.freeD])

end
end V6.Row.Retain