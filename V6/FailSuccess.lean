import V6.FailSuccessDense
import V6.FailUsable

/-! Apply the success mass bound to the selected paths in an actual
unbounded-deficiency realization. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

namespace Data
open FailDraw
variable (q : Data G P x y e false R l)
  {ε : ℝ} {E : Finset (V × V)} {B : Finset (Fin D)}

def successMass (z : V) (p : V × V) : ℝ :=
  successes (P.missing x) (edgeLabel P p.1 p.2 e) (fun d i j =>
    Usable P x y z p.1 p.2 (q.A z) e (edgeLabel P z p.1 e) (edgeLabel P p.1 p.2 e)
      d i j (q.W z) l)

def accept (z : V) := Accepts P x (q.A z) e (q.W z)

theorem avoid_success (hk : 2 ≤ (P.missing x).card)
    (hkε : 271 ≤ ε*(P.missing x).card) (good : ε*D ≤ q.successMass z p)
    (sz : B.card ≤ 90) (gf : edgeLabel P p.1 p.2 e ∉ B) :
    ∃ d i j,
      Usable P x y z p.1 p.2 (q.A z) e (edgeLabel P z p.1 e)
        (edgeLabel P p.1 p.2 e) d i j (q.W z) l ∧ Disjoint ({d,i,j}:Finset (Fin D)) B :=
  success_avoid _ _ _ hk hkε good sz gf

theorem path_density (hz : z ∈ q.S) (hk : 2 ≤ (P.missing x).card)
    (hkε : 271 ≤ ε*(P.missing x).card) (good : ε*D ≤ q.successMass z p) :
    ε/2*D*(P.missing x).card ≤ ((FailCover.pairs (P.missing x) (q.accept z) p).card:ℝ) := by
  unfold successMass at good
  exact success_dense (fun _ _ _ u => u.1) (q.fail.size z (q.sub hz)) hk hkε good

theorem success_four (hz : z ∈ q.S) (sub : E ⊆ q.paths z) (pack : q.packed z E)
    (hp : 0 < ε) (hk : 2 ≤ (P.missing x).card) (hkε : 271 ≤ ε*(P.missing x).card)
    (good : ∀ p ∈ E, ε*D ≤ q.successMass z p)
    (many : 24 ≤ ((ε/2)/2)^6*E.card) :
    ∃ δ i a, q.CommonPaths z E (P.missing x) (q.accept z) δ i a :=
  q.common_four hz sub pack (half_pos hp) (by linarith only [hkε])
    (fun p hm => q.path_density hz hk hkε (good p hm)) many

theorem success_bound (hz : z ∈ q.S) (sub : E ⊆ q.paths z)
    (hp : 0 < ε) (hk : 2 ≤ (P.missing x).card) (hkε : 271 ≤ ε*(P.missing x).card)
    (good : ∀ p ∈ E, ε*D ≤ q.successMass z p)
    (no : ∀ δ i a, ¬ q.CommonPaths z E (P.missing x) (q.accept z) δ i a) :
    q.bounded z E ⌈24/((ε/2)/2)^6⌉₊ :=
  q.no_common_bound hz sub (half_pos hp) (by linarith only [hkε])
    (fun p hm => q.path_density hz hk hkε (good p hm)) no

end Data
end
end V6.FailCover
