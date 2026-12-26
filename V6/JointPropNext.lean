import V6.JointPropOffer
import V6.JointSupply

/-! Lifting the heavy-edge induction by one level. Only the inside
part of the move palette can remove rich targets. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D}
  {x y z t v : V} {i i' c δ δ' : Fin D} {H K J I L R B : Finset (Fin D)}
  {j n N l b : ℕ} {fixed : Bool}

variable {r : ℕ} {T : Fin D → Finset (Fin D)}

theorem Many.mono (q : Many R K fixed r) (s : K ⊆ J) : Many R J fixed r := by
  cases fixed
  · exact le_trans q (Nat.mul_le_mul_left r (card_le_card s))
  · exact le_trans q (card_le_card s)

omit [Fintype V] in
theorem Room.rich_targets (a : Room P x I R fixed l b r n)
    (m : Allowed P x y v fixed I l H)
    (sub : ∀ d ∈ L, T d ⊆ R)
    (many : ∀ d ∈ L, Many R (T d) fixed r)
    (big : 2*r*(N+6) < L.card) :
    2 ≤ (rich L R T (N+6) \ H).card ∧
      Many R (rich L R T (N+6) \ H) fixed (4*r) := by
  have rp := a.pos
  cases fixed
  · obtain ⟨eq,low⟩ := a.large rfl
    have broad : (8+l) + (11+2*l) ≤ b := a.palettes
    have cap := m.ins rfl
    have cost : 4*r*(H ∩ P.missing x).card ≤ R.card := by
      rw [mul_comm 4 r,mul_assoc]
      exact (Nat.mul_le_mul_left r (by omega : 4*(H ∩ P.missing x).card ≤ 2*b+5)).trans low
    have u := rich_after sub (r := r) (fun d hd => many d hd) big cost
    have same : rich L R T (N+6) \ (H ∩ P.missing x) = rich L R T (N+6) \ H := by
      ext i
      simp only [mem_sdiff,mem_inter]
      constructor
      · exact fun h => ⟨h.1,fun ih => h.2 ⟨ih,a.sub (mem_filter.mp h.1).1⟩⟩
      · exact fun h => ⟨h.1,fun h' => h.2 h'.1⟩
    rw [same] at u
    refine ⟨?_,u⟩
    have lo : 4*r*2 ≤ R.card := by
      rw [mul_comm 4 r,mul_assoc]
      exact (Nat.mul_le_mul_left r (by omega : 4*2 ≤ 2*b+5)).trans low
    exact Nat.le_of_mul_le_mul_left (lo.trans u) (by omega)
  · obtain ⟨eq,size⟩ := a.fixed_size rfl
    have dj : Disjoint R H := eq.symm ▸ m.reserve.symm
    have kept : rich L R T (N+6) \ H = rich L R T (N+6) :=
      sdiff_eq_self_of_disjoint (dj.mono_left (filter_subset _ _))
    rw [kept]
    have low : 2*(N+6) < L.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*r)) big
    have u := two_rich sub size (fun d hd => many d hd) low
    exact ⟨u,u⟩

theorem supply_next (blank : P.Blank x y) (adj : P.adj x v)
    (a : Room P x I R fixed l b r n) (m : Allowed P x y v fixed I l H)
    (tx : t ≠ x) (ty : t ≠ y) (vt : P.edge v t c) (ch : c ∉ H)
    (labels : L ⊆ P.missing t) (avoid : Disjoint H L)
    (out : fixed = true → ∀ d ∈ L, d ∉ P.missing x)
    (many : ∀ d ∈ L, Many R (targets P x t d R fixed j n) fixed r)
    (big : 2*r*(N+6) < L.card) (budget : b+N+j+12 ≤ n) :
    Supply P x y c R fixed (j+1) N (4*r) := by
  let T := fun d => targets P x t d R fixed j n
  let U := rich L R T (N+6) \ H
  obtain ⟨d,dl⟩ := card_pos.mp (show 0 < L.card by omega)
  have cx := no_inside_edge blank adj a m tx vt ch (mem_missing.mp (labels dl))
    (disjoint_right.mp avoid dl) (many d dl)
  have sub (d) (_ : d ∈ L) : T d ⊆ R := filter_subset _ _
  obtain ⟨two,plenty⟩ := a.rich_targets m sub many big
  have cap := a.cap m
  have step (i) (hi : i ∈ U) :=
    promote (N := N) blank adj tx ty vt m ch cx a.sub labels avoid out (le_refl _)
      (by omega) two hi
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by unfold U; omega)
  refine ⟨cx,(step i hi).1,?_⟩
  intro z mz
  apply plenty.mono
  intro p hp
  have pr := (mem_filter.mp (mem_sdiff.mp hp).1).1
  have pc : p ≠ c := by rintro rfl; exact cx (a.sub pr)
  exact mem_filter.mpr ⟨pr,pc,(step p hp).2 z mz⟩

end
end V6.Joint
