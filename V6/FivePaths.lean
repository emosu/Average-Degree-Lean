import V6.FiveSelect
import V6.SixCount

namespace V6.Five
open Color Graph Graph.Chain Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {K : Finset (Fin D)} {x y z : V} {e a : Fin D}

/-- General palette version. -/
theorem atMostFive (h : Base G P K x y z e) : (paths G P K x y z).card ≤ 5 := by
  by_contra! h6
  obtain ⟨M,d,charged,sub,unique,pair,small⟩ := sixPaths h h6
  exact Arms.six_count K M d charged sub unique pair small h.size

/-- Lemma 3.4, with P denoting the prescribed coloring of G-xy.
The palette is M(x) together with the designated color missing at y. -/
theorem lemma_3_4 (crit : G.Critical D) (large : 34 ≤ D) (small : 3 * G.deg x < D)
    (frame : Frame G P x y) (my : P.miss y e)
    (ea : P.edge y z a) (ma : P.miss x a) :
    (paths G P (insert e (P.missing x)) x y z).card ≤ 5 :=
  atMostFive (start crit large small frame my ea ma)

end V6.Five
