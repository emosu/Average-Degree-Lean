import V6.Sweep
import V6.FanRotate

/-! The local completion at a destination in Section 7.1. -/
namespace V6.Color
open scoped Classical
noncomputable section
namespace Mask
variable {V : Type} {D : ℕ} {P Q : Color V D} {x y v u t w r s : V}
  {a i j e b c d f : Fin D}

structure Points (x y v u t : V) : Prop where
  xy : x ≠ y
  xv : x ≠ v
  xu : x ≠ u
  xt : x ≠ t
  yv : y ≠ v
  yu : y ≠ u
  yt : y ≠ t
  vu : v ≠ u
  vt : v ≠ t
  ut : u ≠ t

structure Palette (a i j e : Fin D) : Prop where
  ai : a ≠ i
  aj : a ≠ j
  ae : a ≠ e
  ij : i ≠ j
  ie : i ≠ e
  je : j ≠ e

/-- No completion after any recoloring of the remaining edges. The order
of the four colors here and below is xv, xy, yu, vt. -/
def Deny (P : Color V D) (x y v u t : V) : Prop :=
  ∀ Q : Color V D, (∀ r s, Q.adj r s ↔ P.adj r s) →
  ∀ b c d f : Fin D, b ≠ c → c ≠ d → b ≠ f →
    Q.miss x b → Q.miss v b → Q.miss x c → Q.miss y c →
    Q.miss y d → Q.miss u d → Q.miss v f → Q.miss t f → False

theorem Deny.trans (h : Deny P x y v u t) (hQ : ∀ r s, Q.adj r s ↔ P.adj r s) :
    Deny Q x y v u t :=
  fun R hr => h R (fun r s => (hr r s).trans (hQ r s))

theorem Deny.now (h : Deny P x y v u t) :
    ∀ b c d f : Fin D, b ≠ c → c ≠ d → b ≠ f →
    P.miss x b → P.miss v b → P.miss x c → P.miss y c →
    P.miss y d → P.miss u d → P.miss v f → P.miss t f → False :=
  h P (fun _ _ => Iff.rfl)

theorem unchanged (m : P.miss w c) (hi : c ≠ i) (hj : c ≠ j) :
    (P.change i j r).miss w c := by
  rw [change_miss, Equiv.swap_apply_of_ne_of_ne hi hj, ite_self]
  exact m

theorem away (m : P.miss w c) (hl : ¬ P.link i j r w) :
    (P.change i j r).miss w c := by rwa [change_miss, if_neg hl]

theorem both (h : P.miss w i) (g : P.miss w j) :
    (P.change i j r).miss w i ∧ (P.change i j r).miss w j := by
  by_cases hl : P.link i j r w <;> simp [change_miss, hl, h, g]

theorem left (h : P.miss w j) (hl : P.link i j r w) :
    (P.change i j r).miss w i := by rwa [change_miss, if_pos hl, Equiv.swap_apply_left]

theorem right (h : P.miss w i) (hl : P.link i j r w) :
    (P.change i j r).miss w j := by rwa [change_miss, if_pos hl, Equiv.swap_apply_right]

variable [Fintype V]

theorem exclude (ne : i ≠ j) (h : P.link i j r s)
    (rs : r ≠ s) (rw : r ≠ w) (sw : s ≠ w)
    (hr : P.miss r i ∨ P.miss r j) (hs : P.miss s i ∨ P.miss s j)
    (hw : P.miss w i ∨ P.miss w j) : ¬ P.link i j r w := by
  intro hl
  exact (third ne rs hr hs hw h hl).elim (Ne.symm rw) (Ne.symm sw)


end Mask
end
end V6.Color
