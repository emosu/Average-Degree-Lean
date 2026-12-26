import V6.FailOmitReserve
import V6.FailSelect
import V6.InitialNumericGraph

/-! Walks remaining after the preliminary exclusions. The endpoints x and y
can still occur as the middle vertex, and t = y is tested directly. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)}
open FailSelect Row Row.Retain DCount.Initial
variable {z : V} {a e β g : Fin D} {l : ℕ} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R F : Finset (Fin D)} {S : Finset V} {W : V → Finset (Fin D)} {A : V → Fin D}

def live (G : Graph V) (P : Color V D) (x _y z w : V) (a e : Fin D) (fixed : Bool)
    (R F : Finset (Fin D)) : Finset V :=
  (G.N w).filter fun t => x ≠ t ∧ z ≠ t ∧
    ∃ β g, P.edge z w β ∧ β ∉ deny P x R F ∧
      P.edge w t g ∧ g ∉ excluded P x a e fixed F

def surviving (G : Graph V) (P : Color V D) (x y : V) (S : Finset V) (A : V → Fin D)
    (e : Fin D) (fixed : Bool) (R : Finset (Fin D)) (W : V → Finset (Fin D)) (L : V → ℝ) :=
  ∑ z ∈ S, ∑ w ∈ G.N z, ∑ t ∈ live G P x y z w (A z) e fixed R (W z), L t

theorem live_info (ht : t ∈ live G P x y z w a e fixed R F) :
    x ≠ t ∧ z ≠ t ∧ P.edge z w (edgeLabel P z w e) ∧ edgeLabel P z w e ∉ deny P x R F ∧
    P.edge w t (edgeLabel P w t e) ∧ edgeLabel P w t e ∉ excluded P x a e fixed F := by
  obtain ⟨_,xt,zt,b,c,zw,bf,wt,cf⟩ := mem_filter.mp ht
  rw [edgeLabel_eq zw,edgeLabel_eq wt]
  exact ⟨xt,zt,zw,bf,wt,cf⟩

theorem live_terminal (ht : t ∈ live G P x y z w a e fixed R F) (yt : y ≠ t) :
    Terminal P x y z w t (excluded P x a e fixed F) (edgeLabel P w t e) := by
  obtain ⟨xt,zt,_,_,wt,cf⟩ := live_info ht
  exact ⟨xt,yt,zt,wt,cf⟩

theorem live_base (fail : Fails P x y e fixed (P.missing x) R S W)
    (hz : z ∈ S) (yz : P.edge y z a)
    (wit : P.witness x y z a e fixed (P.missing x) R l (W z))
    (sz : fixed = true → 11 ≤ R.card) (xw : x ≠ w) (yw : y ≠ w)
    (ht : t ∈ live G P x y z w a e fixed R (W z)) :
    Base P x y z w a e (edgeLabel P z w e) fixed R (W z) l := by
  obtain ⟨_,_,zw,free,_⟩ := live_info ht
  have xz : x ≠ z := fun eq => fail.blank.empty ⟨_,eq.symm ▸ P.symm yz⟩
  refine ⟨fail.blank,xz,xw,yw,yz,zw,fail.eta,wit,fail.subset,fail.all,?_,sz,free⟩
  intro fixed' ma
  obtain ⟨b,yz',_,_,mark,_⟩ := fail.atZ z hz
  cases P.uniq yz yz'
  exact Bool.false_ne_true ((mark (mem_missing.mp ma)).2.symm.trans fixed')

end
end V6.FailOmit
