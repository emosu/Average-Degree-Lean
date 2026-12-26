import V6.LowSquareBase
import V6.ConcentrationFlip
import Mathlib.Tactic.DeriveFintype

/-! Single-blank counts for the proof of Lemma 3.5. Counts aggregate
over the full prescribed coloring space, without normalization. -/
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section

structure Tag (V : Type) (D : ℕ) where
  z : V
  w : V
  a : Fin D
  b : Fin D
  c : Fin D
deriving Fintype

variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a b c i j : Fin D}

structure Setup (G : Graph V) (P : Color V D) (x y : V) (e : Fin D) : Prop where
  crit : G.Critical D
  large : 34 ≤ D
  low : 3 * G.deg x < D
  frame : Frame G P x y
  my : P.miss y e

structure AtT (G : Graph V) (P : Color V D) (x y : V) (e : Fin D) (t : V) : Prop extends
    Setup G P x y e where
  xt : x ≠ t
  small : 3 * G.deg t < D

def pal (P : Color V D) (x : V) (e : Fin D) := insert e (P.missing x)
abbrev Obs (P : Color V D) (x y : V) := Space P x y × Tag V D
structure Line (Q : Space P x y) (t : V) (r : Tag V D) : Prop where
  inside : r.a ∈ P.missing x
  yz : Q.val.edge y r.z r.a
  zw : Q.val.edge r.z r.w r.b
  wt : Q.val.edge r.w t r.c

def rows (P : Color V D) (x y t : V) (E : Obs P x y → Prop) : Finset (Obs P x y) :=
  univ.filter fun u => Line u.1 t u.2 ∧ E u

def N11 (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  rows P x y t fun u => u.2.b ∈ pal P x e ∧ u.2.c ∈ pal P x e
def N10 (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  rows P x y t fun u => u.2.b ∈ pal P x e ∧ u.2.c ∉ pal P x e
def N01 (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  rows P x y t fun u => u.2.b ∉ pal P x e ∧ u.2.c ∈ pal P x e
def N00 (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  rows P x y t fun u => u.2.b ∉ pal P x e ∧ u.2.c ∉ pal P x e
def Jset (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  (N01 P x y e t).filter fun u => u.2.c ≠ u.2.a
def Iset (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  (Jset P x y e t).filter fun u => u.1.val.miss t u.2.b

def endpoints (Q : Space P x y) (t : V) (b : Fin D) :=
  (P.missing x).filter fun i => Q.val.miss t i ∧ Q.val.link i b x t

def Cset (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  (univ : Finset (Space P x y × Fin D × Fin D)).filter
    fun u => u.2.1 ∉ pal P x e ∧ u.2.2 ∈ endpoints u.1 t u.2.1

def Eset (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  (Iset P x y e t).filter fun u =>
    if u.2.c = e then u.1.val.link u.2.b u.2.c t y
    else u.1.val.link u.2.b u.2.c t x

def Imset (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  (N10 P x y e t).filter fun u => u.1.val.miss t u.2.b ∧
    (u.2.b = e ∨ ¬ u.1.val.link u.2.b u.2.c x t)

variable {Q : Space P x y} {r : Tag V D} {o : Obs P x y}
theorem mem_rows {E : Obs P x y → Prop} :
    o ∈ rows P x y t E ↔ Line o.1 t o.2 ∧ E o := by simp [rows]

theorem Setup.sample (h : Setup G P x y e) (Q : Space P x y) : Frame G Q.val x y :=
  LowSquare.sample h.frame Q

theorem Line.mark (l : Line Q t r) : r.z ∈ Q.val.marks x y :=
  mem_filter.mpr ⟨mem_univ _,r.a,(Q.property.2.1 _).mpr
    (mem_missing.mp l.inside),l.yz⟩

theorem AtT.ty (h : AtT G P x y e t) : t ≠ y := by
  intro he
  exact Five.low_not_adj h.crit h.low h.small (he.symm ▸ h.frame.blank)
theorem AtT.zt (h : AtT G P x y e t) (l : Line Q t r) : r.z ≠ t := by
  intro he
  exact Five.low_not_mark h.crit h.low (h.sample Q) h.small (he ▸ l.mark)
theorem AtT.xw (h : AtT G P x y e t) (l : Line Q t r) : x ≠ r.w := by
  intro he
  exact Five.low_not_adj h.crit h.low h.small (he.symm ▸ (h.sample Q).edge l.wt)
theorem AtT.yw (h : AtT G P x y e t) (l : Line Q t r)
    (hc : r.c ∈ pal P x e) : y ≠ r.w := by
  intro he
  have edge : Q.val.edge y t r.c := he.symm ▸ l.wt
  rcases mem_insert.mp hc with ep|mi
  · exact (Q.property.2.2 _).mpr h.my ⟨_, ep ▸ edge⟩
  · exact Five.low_not_mark h.crit h.low (h.sample Q) h.small
      (mem_filter.mpr ⟨mem_univ _,r.c,(Q.property.2.1 _).mpr (mem_missing.mp mi),edge⟩)
end
end V6.LCount
