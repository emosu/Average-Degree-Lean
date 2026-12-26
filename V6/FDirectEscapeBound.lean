import V6.FDirectEscapeSum
import V6.RetainDispatch

/-! Direct estimate on the number of all remaining tests at one failure,
with the post-table losses left as their actual cardinalities. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z t : V}
    {a e g d i j c : Fin D} {A O F : Finset (Fin D)}

theorem triples_bound (hA : n ≤ (choices P x F a e).card) (hn : 11 ≤ n) :
    ((Initial.triples P x y z F a e).card:ℝ) ≤
      Direct.cost P x (choices P x F a e) (P.outside x e) +
      (F1 n*(P.missing x).card*((P.outside x e).card:ℝ) +
        F2 n*((P.outside x e).card:ℝ)*((P.outside x e).card-1)) +
      lateCost P x z e (choices P x F a e) (P.outside x e) := by
  have out {i} (h : i ∈ P.outside x e) : i ∉ P.missing x :=
    mt mem_missing.mp (mem_filter.mp h).2.1
  rw [triples_reindex]
  apply allRows_bound sdiff_subset hn
  · exact fun _ hg _ hd => targets_ii hg hd
  · exact fun _ hg _ hd => targets_io hg (out hd) hA hn
  · exact fun _ hg _ hd => targets_oi (out hg) hd hA hn
  · exact fun _ hg _ hd => targets_oo (out hg) (out hd) hA hn

end
end V6.DCount.Dispatch
