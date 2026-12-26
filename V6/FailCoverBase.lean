import V6.FailOmitPre
import V6.FailDrawBase
import V6.FailFirst
import V6.FailPairPrefix

/-! A realization of the failure count. S may be all failures or just
the marks, and Z is kept separately for computing the forced colors.
The integer l denotes the preceding level. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

structure Data (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (R : Finset (Fin D)) (l : ℕ) where
  S : Finset V
  Z : Finset V
  W : V → Finset (Fin D)
  frame : Frame G P x y
  fail : Fails P x y e fixed (P.missing x) R Z W
  sub : S ⊆ Z
  wit : ∀ z ∈ Z, ∀ a, P.edge y z a → P.witness x y z a e fixed (P.missing x) R (l+1) (W z)
  size : fixed = true → 11 ≤ R.card

namespace Data
variable (q : Data G P x y e fixed R l)

def A (_q : Data G P x y e fixed R l) (z : V) := edgeLabel P y z e

def ends (z w : V) := live G P x y z w (q.A z) e fixed R (q.W z)

def omitSet (z : V) := excluded P x (q.A z) e fixed (q.W z)

def labels (z w t : V) : Finset (Fin D) :=
  if w = x ∨ w = y ∨ t = y then P.missing t \ q.omitSet z else
    tests P x y z w t (q.A z) e (edgeLabel P z w e) fixed R (q.W z) (edgeLabel P w t e)

def charged (d : Fin D) (t : V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ q.S ∧ p.2 ∈ G.N p.1 ∧ t ∈ q.ends p.1 p.2 ∧
    d ∈ q.labels p.1 p.2 t

def mass (L : V → ℝ) := surviving G P x y q.S q.A e fixed R q.W L

omit [Fintype V] in
theorem edge (hz : z ∈ q.S) : P.edge y z (q.A z) := by
  obtain ⟨a,ha,_⟩ := q.fail.atZ z (q.sub hz)
  rwa [A,edgeLabel_eq ha]

omit [Fintype V] in
theorem witnessed (hz : z ∈ q.S) :
    P.witness x y z (q.A z) e fixed (P.missing x) R (l+1) (q.W z) :=
  q.wit z (q.sub hz) _ (q.edge hz)

theorem subset : q.S ⊆ G.N y :=
  fun _ hz => mem_N.mpr (q.frame.edge (q.edge hz))

theorem card (h : G.Critical D) : q.S.card ≤ D :=
  (card_le_card q.subset).trans (h.cap y)

omit [Fintype V] in
theorem omit_size (hz : z ∈ q.S) :
    (q.omitSet z).card ≤ 3 + if fixed then (P.missing x).card else 0 := by
  let U := if fixed then P.missing x else ∅
  have hc : U.card = if fixed then (P.missing x).card else 0 := by unfold U; split <;> simp
  have c := (card_insert_le e (insert (q.A z) (q.W z ∪ U))).trans (Nat.succ_le_succ
    ((card_insert_le (q.A z) (q.W z ∪ U)).trans (Nat.succ_le_succ (card_union_le (q.W z) U))))
  exact c.trans (by rw [hc]; have := q.fail.size z (q.sub hz); omega)

theorem base (hz : z ∈ q.S) (xw : x ≠ w) (yw : y ≠ w) (ht : t ∈ q.ends z w) :
    Base P x y z w (q.A z) e (edgeLabel P z w e) fixed R (q.W z) (l+1) :=
  live_base q.fail (q.sub hz) (q.edge hz) (q.witnessed hz) q.size xw yw ht

theorem within : FailWalk.within G q.S q.charged := by
  intro d t p hm
  obtain ⟨_,hz,hw,ht,_⟩ := mem_filter.mp hm
  exact ⟨hz,mem_N.mp hw,mem_N.mp (mem_filter.mp ht).1⟩

omit [Fintype V] in
theorem label_sub (z w t : V) : q.labels z w t ⊆ P.missing t \ q.omitSet z := by
  unfold labels
  split
  · exact Subset.refl _
  intro d hd
  obtain ⟨m,n⟩ := mem_sdiff.mp (mem_filter.mp hd).1
  exact mem_sdiff.mpr ⟨m,fun h => n (mem_insert_of_mem (mem_union_left _ h))⟩

theorem fixed_allowed (q : Data G P x y e true R l) :
    ∀ d t, ∀ p ∈ q.charged d t, FailWalk.Allowed P x R d t p := by
  rintro d t ⟨z,w⟩ hm
  obtain ⟨_,hz,_,ht,dm⟩ := mem_filter.mp hm
  obtain ⟨xt,_,_,_,wt,gf⟩ := live_info ht
  change d ∈ q.labels z w t at dm
  unfold labels at dm
  split at dm
  · next init => exact direct_allowed q.frame.B q.fail.eta xt wt gf init dm R z
  · next n =>
      simp only [not_or] at n
      exact (q.base hz (Ne.symm n.1) (Ne.symm n.2.1) ht).allowed
        (live_terminal ht (Ne.symm n.2.2)) dm

theorem unbounded_allowed (q : Data G P x y e false R l) :
    ∀ d t, ∀ p ∈ q.charged d t, FailDraw.Allowed P x y e l d t p := by
  rintro d t ⟨z,w⟩ hm
  obtain ⟨_,hz,_,ht,dm⟩ := mem_filter.mp hm
  obtain ⟨xt,_,zw,_,wt,gf⟩ := live_info ht
  change d ∈ q.labels z w t at dm
  unfold labels at dm
  split at dm
  · next init =>
      have wit := q.witnessed hz
      have all := Eq.mp (congrArg (fun I => P.witness x y z (q.A z) e false
        (P.missing x) I (l+1) (q.W z)) (q.fail.all rfl)) wit
      exact FailDraw.direct q.frame.B q.fail.eta xt wt gf init dm (q.edge hz) all zw
  · next n =>
      simp only [not_or] at n
      exact FailDraw.ordinary (q.base hz (Ne.symm n.1) (Ne.symm n.2.1) ht)
        (live_terminal ht (Ne.symm n.2.2)) dm

theorem «prefix» (q : Data G P x y e true R l) :
    FailWalk.Prefix P x y e (P.missing x) R l q.charged := by
  rintro d t ⟨z,w⟩ hm g wg
  obtain ⟨_,hz,_,ht,dm⟩ := mem_filter.mp hm
  obtain ⟨_,_,_,_,wt,gf⟩ := live_info ht
  have df := (mem_sdiff.mp (q.label_sub z w t dm)).2
  have wf : g ∉ q.omitSet z := (P.uniq wt wg) ▸ gf
  simp only [omitSet,excluded,if_true,mem_insert,mem_union,not_or] at df wf
  refine ⟨q.A z,q.W z,q.edge hz,?_,q.witnessed hz,Ne.symm df.2.1,
    Ne.symm wf.2.1,df.2.2.1,wf.2.2.1⟩
  obtain ⟨a,ea,_,_,mr,_⟩ := q.fail.atZ z (q.sub hz)
  cases P.uniq (q.edge hz) ea
  exact fun m => Bool.false_ne_true (mr (mem_missing.mp m)).2.symm

end Data
end
end V6.FailCover
