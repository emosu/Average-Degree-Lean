import V6.FailFourFinish
import V6.FailUsableArm
import V6.FailSuccess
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


theorem large_bounded (hz : z ∈ q.S) (hp : 0 < ε)
    (hk : 2 ≤ (P.missing x).card) (hkε : 271 ≤ ε*(P.missing x).card)
    (ll : 40 ≤ l) (sub : E ⊆ q.paths z) (good : ∀ p ∈ E, ε*D ≤ q.successMass z p) :
    q.bounded z E ⌈24/((ε/2)/2)^6⌉₊ := by
  have hr := q.fail.all rfl
  subst R
  apply q.success_bound hz sub hp hk hkε good
  intro δ h u c
  obtain ⟨cl,Q,off,J,sj,sb,miss⟩ := LastArms.supply_six
    (w := fun j => (u j).1) (r := fun j => (u j).2)
    c.common.left c.common.right c.common.cross c.common.inside
    (fun j k => c.accept _ j k)
  obtain ⟨a,ha,aw,ew,_⟩ := q.fail.atZ z (q.sub hz)
  have nw : q.A z ∉ q.W z := (P.uniq ha (q.edge hz)) ▸ aw
  refine LastArms.conflict (w := fun j => (u j).1) (r := fun j => (u j).2)
    (H := fun j => q.colors z (u j))
    q.fail.blank q.fail.eta (q.edge hz) (q.witnessed hz)
    c.sites (list_size δ h) (q.fail.size _ (q.sub hz)) ll ⟨nw,ew⟩ cl off sj sb miss
    (fun _ => card_le_two) c.disj ?_ ?_
  · intro j
    refine disjoint_union_right.mpr ⟨c.avoids j,?_⟩
    obtain ⟨d,i,k,test,_⟩ := q.avoid_success (B := ∅) hk hkε
      (good _ (c.mem j)) (by simp) (by simp)
    have bf := test.1.bf
    have gf := test.1.term.free
    simp only [excluded, Bool.false_eq_true, if_false, union_empty] at bf gf
    exact disjoint_insert_left.mpr ⟨bf,disjoint_singleton_left.mpr gf⟩
  intro j B sz dj
  have bo : edgeLabel P z (u j).1 e ∉ B := disjoint_left.mp dj (by simp [colors])
  have go : edgeLabel P (u j).1 (u j).2 e ∉ B := disjoint_left.mp dj (by simp [colors])
  obtain ⟨d,i,k,test,free⟩ := q.avoid_success hk hkε (good _ (c.mem j)) sz go
  exact test.arm (q.edge hz) (q.witnessed hz) bo go sz free

end Data
end
end V6.FailCover