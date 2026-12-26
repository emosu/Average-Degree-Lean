import V6.FailSelectDirectDispatch

/-! Eligible charges from the unbounded range. The index l refers
to the preceding level. Both kinds of row have the same interface. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}

variable [Fintype V]

def Allowed (P : Color V D) (x y : V) (e : Fin D) (l : ℕ) (d : Fin D) (t : V) (p : V × V) :=
  ∃ g β, P.edge p.1 p.2 β ∧ P.edge p.2 t g ∧ P.miss t d ∧ t ≠ x ∧
    ∃ T ⊆ P.missing x, T.card ≤ 15 ∧ g ∉ T ∧ d ∉ T ∧
      ∀ i j, Draw P x g d i j → Disjoint ({i,j} : Finset (Fin D)) T →
        FirstLoss P x t g d i j ∨ TableLoss P x y p.1 p.2 t e g d i j l ∨
          RowLoss P x p.1 p.2 t β g d i j

theorem ordinary (s : Base P x y z w a e β false I W (l+1))
    (t₀ : Row.Retain.Terminal P x y z w t (excluded P x a e false W) g)
    (dm : d ∈ tests P x y z w t a e β false I W g) :
    Allowed P x y e l d t (z,w) :=
  ⟨g,β,s.zw,t₀.edge,mem_missing.mp (mem_sdiff.mp (mem_filter.mp dm).1).1,
    t₀.xt.symm,s.dispatch t₀ dm⟩

theorem direct (blank : P.Blank x y) (he : P.miss y e)
    (xt : x ≠ t) (wt : P.edge w t g) (gf : g ∉ excluded P x a e false W)
    (init : w=x ∨ w=y ∨ t=y) (dm : d ∈ P.missing t \ excluded P x a e false W)
    (yz : P.edge y z a) (wit : P.witness x y z a e false (P.missing x) (P.missing x) (l+1) W)
    (zw : P.edge z w β) :
    Allowed P x y e l d t (z,w) := by
  obtain ⟨T,ti,ts,tg,td,ok⟩ := direct_dispatch blank he xt wt gf init dm yz wit
  exact ⟨g,β,zw,wt,mem_missing.mp (mem_sdiff.mp dm).1,xt.symm,
    T,ti,by omega,tg,td,fun _ _ dr dj => (ok _ _ dr dj).imp_right Or.inl⟩

end
end V6.FailDraw
