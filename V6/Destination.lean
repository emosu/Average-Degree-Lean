import V6.MaskSetup
import V6.MaskSwitch
import V6.FanDegree
import Mathlib.Data.Fintype.Option

namespace V6.Color
namespace Mask
variable {V : Type} {D : ℕ} {P : Color V D} {x y v u t : V} {a i j e : Fin D}

/-- Add an isolated vertex, reserving it for a pendant edge. -/
def extendV (P : Color V D) : Color (Option V) D where
  edge r s c := ∃ w z, r = some w ∧ s = some z ∧ P.edge w z c
  symm := by
    rintro _ _ c ⟨w,z,rfl,rfl,h⟩
    exact ⟨z,w,rfl,rfl,P.symm h⟩
  loop := by
    rintro _ c ⟨w,z,rfl,h,g⟩
    cases h
    exact P.loop g
  det := by
    rintro _ _ _ c ⟨w,z,rfl,rfl,h⟩ ⟨l,k,hl,rfl,g⟩
    cases hl
    exact congrArg some (P.det h g)
  uniq := by
    rintro _ _ c d ⟨w,z,rfl,rfl,h⟩ ⟨l,k,hl,hk,g⟩
    cases hl; cases hk
    exact P.uniq h g

def restrictV (Q : Color (Option V) D) : Color V D where
  edge r s c := Q.edge (some r) (some s) c
  symm := fun h => Q.symm h
  loop := fun h => Q.loop h
  det := fun h g => Option.some.inj (Q.det h g)
  uniq := fun h g => Q.uniq h g

def pendant (m : P.miss v i) : Color (Option V) D :=
  fill (P := extendV P) (x := some v) (y := none) (i := i)
    (by simp) (by simp [adj, extendV])
    (by
      rintro ⟨t, w,z,h,_,g⟩
      cases h
      exact m ⟨_,g⟩)
    (by simp [miss, sees, extendV])

theorem pend_edge (m : P.miss v i) {r s : V} {b : Fin D} (h : P.edge r s b) :
    (pendant m).edge (some r) (some s) b := .inl ⟨r,s,rfl,rfl,h⟩

theorem pend_miss (m : P.miss v i) {r : V} {b : Fin D} (hr : P.miss r b)
    (hh : r ≠ v ∨ b ≠ i) : (pendant m).miss (some r) b := by
  rintro ⟨w,⟨p,q,h,_,g⟩|⟨⟨h,_⟩|⟨_,h⟩,eq⟩⟩
  · cases h
    exact hr ⟨_,g⟩
  · exact (hh.resolve_right (not_not.mpr eq)) (Option.some.inj h)
  · contradiction

theorem pend_adj (m : P.miss v i) {r s : V} :
    (pendant m).adj (some r) (some s) ↔ P.adj r s := by
  simp [pendant, fill_adj, aug, adj, fill, extendV]

theorem pend_blank (m : P.miss v i) (h : P.Blank x y) :
    (pendant m).Blank (some x) (some y) := by
  refine ⟨fun a => h.ne (Option.some.inj a), fun a => h.empty ((pend_adj m).mp a), ?_⟩
  intro Q hq
  apply h.block (restrictV Q)
  intro r s
  change Q.adj (some r) (some s) ↔ _
  rw [hq,aug,pend_adj,aug]
  simp

variable [Fintype V]

theorem edgeCase (B : P.Blank x y) (hxv : P.edge x v a) (hyu : P.edge y u a)
    (hxi : P.miss x i) (hxj : P.miss x j) (hye : P.miss y e) (hui : P.miss u i)
    (hij : i ≠ j) (hvt : P.edge v t i) (htj : P.miss t j) : False := by
  obtain ⟨Q,p,k,h,xa,xi,xj,ya,ye,va,vi,ua,ui,ti,tj⟩ :=
    setup B hxv hyu hxi hxj hye hui hij hvt htj
  exact impossible p k h xa xi xj ya ye va vi ua ui ti tj

end Mask
open Mask
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y v u : V} {a i j : Fin D}

/-- Lemma 7.1, both conclusions in the same original coloring. -/
theorem destination (B : P.Blank x y) (hd : P.deg x y y ≤ D)
    (hyu : P.edge y u a) (hxv : P.edge x v a) (hi : P.miss x i)
    (hj : P.miss x j) (ne : i ≠ j) (hu : P.miss u i) :
    P.sees v i ∧ ∀ t, P.edge v t i → ¬ P.miss t j := by
  obtain ⟨e, he⟩ := exists_miss_end B.empty hd
  refine ⟨?_,fun _ ht => edgeCase B hxv hyu hi hj he hu ne ht⟩
  by_contra hm
  have h : P.miss v i := hm
  have vu : v ≠ u := by
    intro hv
    subst u
    exact B.ne (P.det (P.symm hxv) (P.symm hyu))
  have ie : i ≠ e := by
    rintro rfl
    exact B.block.disj B.ne B.empty hi he
  apply edgeCase (pend_blank h B) (pend_edge h hxv) (pend_edge h hyu)
    (pend_miss h hi (.inl (adj_ne ⟨a,hxv⟩))) (pend_miss h hj (.inr ne.symm))
    (pend_miss h he (.inr ie.symm)) (pend_miss h hu (.inl vu.symm)) ne (t := none)
  · exact .inr ⟨.inl ⟨rfl,rfl⟩,rfl⟩
  · rintro ⟨w,⟨p,q,h,_,_⟩|⟨_,eq⟩⟩
    · contradiction
    · exact ne eq.symm

end V6.Color
