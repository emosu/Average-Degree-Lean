import V6.Sweep
import V6.FanRotate

namespace V6.Row
open Color
variable {V : Type} {D : ℕ}

structure Sites (V : Type) where
  x : V
  y : V
  z : V
  w : V
  t : V
  u : V
  xy : x ≠ y
  xz : x ≠ z
  xw : x ≠ w
  xt : x ≠ t
  xu : x ≠ u
  yz : y ≠ z
  yw : y ≠ w
  yt : y ≠ t
  yu : y ≠ u
  zw : z ≠ w
  zt : z ≠ t
  zu : z ≠ u
  wt : w ≠ t
  wu : w ≠ u
  tu : t ≠ u

def Keeps (K : Finset (Fin D)) (P Q : Color V D) : Prop :=
  ∀ r s i, i ∉ K → (Q.edge r s i ↔ P.edge r s i)

def Completes (K : Finset (Fin D)) (P : Color V D) (x y : V) : Prop :=
  ∃ Q : Color V D, (∀ r s, Q.adj r s ↔ P.aug x y r s) ∧ Keeps K P Q

structure State (K : Finset (Fin D)) (L : Sites V) (P : Color V D)
    (e a b c d m n o l : Fin D) : Prop where
  blank : ¬ P.adj L.x L.y
  blocked : ¬ Completes K P L.x L.y
  ke : e ∈ K
  ka : a ∈ K
  kb : b ∈ K
  kc : c ∈ K
  kd : d ∈ K
  only : ∀ i ∈ K, i ≠ e → P.miss L.x i
  my : P.miss L.y e
  ea : P.edge L.y L.z a
  eb : P.edge L.z L.w b
  ec : P.edge L.w L.t c
  ed : P.edge L.w L.u d
  mt : P.miss L.t m
  nt : P.miss L.t n
  ou : P.miss L.u o
  lu : P.miss L.u l

end V6.Row
