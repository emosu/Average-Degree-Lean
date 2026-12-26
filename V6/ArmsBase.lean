import V6.RowStep
import V6.MaskBase
namespace V6.Arms
open Color
variable {V : Type} {D : ℕ} {P Q : Color V D} {K : Finset (Fin D)}
  {x y z w v t u : V} {a b d c f i j : Fin D}

structure Sites (x y z w v t u : V) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  xw : x ≠ w
  xv : x ≠ v
  xt : x ≠ t
  xu : x ≠ u
  yz : y ≠ z
  yw : y ≠ w
  yv : y ≠ v
  yt : y ≠ t
  yu : y ≠ u
  zw : z ≠ w
  zv : z ≠ v
  zt : z ≠ t
  zu : z ≠ u
  wv : w ≠ v
  wt : w ≠ t
  wu : w ≠ u
  vt : v ≠ t
  vu : v ≠ u

structure Palette (K : Finset (Fin D)) (a b d c f : Fin D) : Prop where
  ka : a ∈ K
  kb : b ∈ K
  kd : d ∈ K
  kc : c ∈ K
  kf : f ∈ K
  ab : a ≠ b
  ad : a ≠ d
  ac : a ≠ c
  af : a ≠ f
  bd : b ≠ d
  bc : b ≠ c
  bf : b ≠ f
  dc : d ≠ c
  df : d ≠ f
  cf : c ≠ f

def Deny (K : Finset (Fin D)) (P : Color V D) (x y z w v t u : V) : Prop :=
  ∀ Q : Color V D, (∀ r s, Q.adj r s ↔ P.adj r s) → Row.Keeps K P Q →
  ∀ i j k l m n : Fin D, i ∈ K → j ∈ K → k ∈ K → l ∈ K → m ∈ K → n ∈ K →
  i ≠ j → j ≠ k → j ≠ l → k ≠ l → k ≠ m → l ≠ n → m ≠ n →
  Q.miss x i → Q.miss y i → Q.miss y j → Q.miss z j → Q.miss z k → Q.miss w k →
  Q.miss z l → Q.miss v l → Q.miss w m → Q.miss t m → Q.miss v n → Q.miss u n → False

structure EndState (K : Finset (Fin D)) (P : Color V D) (x y z w v t u : V)
    (a b d c f : Fin D) : Prop where
  denied : Deny K P x y z w v t u
  ta : P.miss t a
  tb : P.miss t b
  td : P.miss t d
  tc : P.miss t c
  tf : P.miss t f
  ua : P.miss u a
  ub : P.miss u b
  ud : P.miss u d
  uc : P.miss u c
  uf : P.miss u f

theorem triple [Fintype V] (ne : i ≠ j) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : P.miss x i ∨ P.miss x j) (hy : P.miss y i ∨ P.miss y j)
    (hz : P.miss z i ∨ P.miss z j) :
    (¬ P.link i j x y ∧ ¬ P.link i j x z) ∨
    (¬ P.link i j y x ∧ ¬ P.link i j y z) ∨
    (¬ P.link i j z x ∧ ¬ P.link i j z y) := by
  by_cases h : P.link i j x y
  · have hn := Mask.exclude ne h xy xz yz hx hy hz
    exact .inr (.inr ⟨fun g => hn (link_symm g),fun g => hn (h.trans (link_symm g))⟩)
  by_cases g : P.link i j x z
  · exact .inr (.inl ⟨fun k => h (link_symm k),fun k => h (g.trans (link_symm k))⟩)
  exact .inl ⟨h,g⟩

theorem Deny.swap (h : Deny K P x y z w v t u) (ki : i ∈ K) (kj : j ∈ K) (r : V) :
    Deny K (P.change i j r) x y z w v t u :=
  fun Q hh hk => h Q (fun _ _ => (hh _ _).trans change_adj)
    ((Row.keeps_change ki kj P r).trans hk)

end V6.Arms
