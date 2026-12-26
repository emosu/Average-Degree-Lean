import V6.AsLargeRoot
import V6.AsAuxCompare
import V6.UniRate
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint FailWalk DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n k N M : ℕ} {P : Color V D} {G : Graph V}
    {x y t : V} {e : Fin D} {A I : Finset (Fin D)} {ε : ℝ}
open FailWalk.Batch
variable {b : Bool} {r : ℝ}


theorem fixed_row (r : Conditions D M ε) (h : G.Critical D) (f : Frame G P x y)
    (he : P.miss y e) (c : Choice G D x ε) (hx : x ∈ roots G D) (hm : G.p D x ≤ M)
    (good : Tp G D y ≤ Real.log D) :
    ∃ F τ : V → ℝ, RowBound G D M x y c F τ := by
  obtain ⟨I,si,rem,n,hi,paid⟩ := fixed_paid r h f he hx hm good
  have cmp := fixed_compare r h f he c hm good si rem hi
  have hc : correction P x true ≤ ε := by
    rw [correction,if_pos rfl,start_card h f]
    exact (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.succ_le_succ hm)) (Nat.cast_nonneg _)).trans r.small
  exact ⟨_,_,active_row h hx c r.ep.le (freq_bounds _ _ _ _ _ _ _)
    (freq_total f e true I (n+1)) (by unfold correction; positivity) hc cmp
    (gain_test h hx f r.ep.le hc paid)⟩

theorem blank_row (r : Conditions D M ε) (h : G.Critical D) (f : Frame G P x y)
    (he : P.miss y e) (c : Choice G D x ε) (hx : x ∈ roots G D) :
    ∃ F τ : V → ℝ, RowBound G D M x y c F τ := by
  rcases le_or_gt (G.p D x) M with hm|hm
  · by_cases good : Tp G D y ≤ Real.log D
    · exact fixed_row r h f he c hx hm good
    exact ⟨_,_,idle_row h hx c r.ep.le ⟨hm,good⟩⟩
  exact large_row r h f he c hx hm

theorem all_rows (r : Conditions D M ε) (h : G.Critical D) (c : ∀ x, Choice G D x ε) :
    ∃ F τ : V → V → V → ℝ,
      (∀ x ∈ roots G D, ∀ y ∈ G.N x, RowBound G D M x y (c x) (F x y) (τ x y)) ∧
      (∀ x ∈ roots G D, ∀ y ∉ G.N x, τ x y = fun _ => 0) := by
  obtain ⟨a⟩ := Uni.data_exists h (by have := r.hd; omega)
  have each (x y : V) : ∃ F τ : V → ℝ,
      (x ∈ roots G D → y ∈ G.N x → RowBound G D M x y (c x) F τ) ∧
      (y ∉ G.N x → τ = fun _ => 0) := by
    by_cases p : x ∈ roots G D ∧ y ∈ G.N x
    · obtain ⟨F,τ,q⟩ := blank_row r h (a.frame x y p.2) (a.miss x y p.2) (c x) p.1
      exact ⟨F,τ,fun _ _ => q,fun n => (n p.2).elim⟩
    exact ⟨fun _ => 0,fun _ => 0,fun u v => (p ⟨u,v⟩).elim,fun _ => rfl⟩
  choose F τ valid zero using each
  exact ⟨F,τ,fun x hx y hy => valid x y hx hy,fun x _ y hy => zero x y hy⟩

end
end V6.Asym