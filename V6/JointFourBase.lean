import V6.TwoMoves
import V6.LossGraph

/-! Counting distinct edges of one color. If several terminals miss the
same inside color, their chains in that color and a second inside color
must coincide. Otherwise the two preserved moves contradict Lemma 7.2. -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D : ℕ} {P : Color V D} {x y z w v t u : V}
    {i j k c δ : Fin D} {K R : Finset (Fin D)} {E : Finset (V × V)}

def Oriented (E : Finset (V × V)) : Prop := ∀ p ∈ E, (p.2,p.1) ∉ E

theorem move_sweep (mv : P.Moves x y w K) (hi : i ∈ K) (hj : j ∈ K) (z : V) :
    (P.sweep z i j).Moves x y w K := by
  obtain ⟨Q,eq,no,ag⟩ := mv
  refine ⟨Q.sweep z i j,fun r s => ?_,fun a => no (sweep_adj.mp a),?_⟩
  · simpa only [aug,sweep_adj] using eq r s
  intro r s a ha
  have links : P.link i j z r ↔ Q.link i j z r := ⟨ag.link hi hj,ag.symm.link hi hj⟩
  rw [sweep_edge,sweep_edge,links]
  apply ag
  split
  · by_cases h : a = i
    · simpa [h] using hj
    by_cases h' : a = j
    · simpa [h'] using hi
    rwa [Equiv.swap_apply_of_ne_of_ne h h']
  exact ha

theorem both_missing (hi : P.miss x i) (hj : P.miss x j) (t : V) :
    (P.sweep t i j).miss x i ∧ (P.sweep t i j).miss x j := by
  by_cases h : P.link i j t x <;> simp [sweep_miss,h,hi,hj]

theorem sweep_other (ki : k ≠ i) (kj : k ≠ j) :
    (P.sweep t i j).miss x k ↔ P.miss x k := by
  rw [sweep_miss,Equiv.swap_apply_of_ne_of_ne ki kj,ite_self]

theorem terminal_eq {p q : V × V} (ep : P.edge p.1 p.2 c) (eq : P.edge q.1 q.2 c)
    (same : p.2 = q.2) : p = q := by
  rw [same] at ep
  exact Prod.ext (P.det (P.symm ep) (P.symm eq)) same

variable [Fintype V]

theorem deg_sweep (P : Color V D) (x y t z : V) (i j : Fin D) :
    (P.sweep t i j).deg x y z = P.deg x y z := by
  have eq : (P.sweep t i j).aug x y z = P.aug x y z := by
    funext r
    exact propext (by simp only [aug,sweep_adj])
  rw [Color.deg,Color.deg,eq]

theorem same_component (h : P.Blank x y) (hd : ∀ z, P.deg x y z ≤ D)
    (ew : P.edge w t c) (ev : P.edge v u c) (distinct : ¬ (w=v ∧ t=u ∨ w=u ∧ t=v))
    (xt : x ≠ t) (xu : x ≠ u) (mi : P.miss t i) (mi' : P.miss u i)
    (xi : P.miss x i) (xj : P.miss x j) (xk : P.miss x k)
    (cc : ¬ P.miss x c) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (mw : P.Moves x y w {i,j,k,c}) (mv : P.Moves x y v {i,j,k,c}) :
    P.link i j t u := by
  by_contra off
  have ci : c ≠ i := by rintro rfl; exact cc xi
  have cj : c ≠ j := by rintro rfl; exact cc xj
  have hb : (P.sweep t i j).Blank x y := h.transfer (fun _ _ => sweep_adj)
  have cap (z) : (P.sweep t i j).deg x y z ≤ D := by rw [deg_sweep]; exact hd z
  have wi : (P.sweep t i j).edge w t c := (sweep_fixed ci cj).mpr ew
  have vu : (P.sweep t i j).edge v u c := (sweep_fixed ci cj).mpr ev
  obtain ⟨ai,aj⟩ := both_missing xi xj t
  have bad := two_moves hb cap wi vu distinct xt xu (sweep_at_x.mpr mi) ((off_path off).1.mpr mi')
    ai aj ((sweep_other ik.symm jk.symm).mpr xk) (mt (sweep_other ci cj).mp cc) ij ik jk
  exact bad.elim (fun n => n (move_sweep mw (by simp) (by simp) t))
    (fun n => n (move_sweep mv (by simp) (by simp) t))

theorem at_most_two (h : P.Blank x y) (hd : ∀ z, P.deg x y z ≤ D)
    (cc : ¬ P.miss x c) (xi : P.miss x i) (xj : P.miss x j) (xk : P.miss x k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (oriented : Oriented E)
    (all : ∀ p ∈ E, P.edge p.1 p.2 c ∧ p.2 ≠ x ∧ P.miss p.2 i ∧
      P.Moves x y p.1 {i,j,k,c}) : E.card ≤ 2 := by
  have conn (a) (ha : a ∈ E) (b) (hb : b ∈ E) : P.link i j a.2 b.2 := by
    by_cases eq : a=b
    · subst b; exact .refl
    obtain ⟨ea,xa,ma,va⟩ := all a ha
    obtain ⟨eb,xb,mb,vb⟩ := all b hb
    refine same_component h hd ea eb ?_ xa.symm xb.symm ma mb xi xj xk cc ij ik jk va vb
    rintro (⟨r,s⟩|⟨r,s⟩)
    · exact eq (Prod.ext r s)
    · exact oriented a ha ((show b = (a.2,a.1) from Prod.ext s.symm r.symm) ▸ hb)
  by_cases small : E.card ≤ 1
  · omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (lt_of_not_ge small)
  have ne : a.2 ≠ b.2 := fun m => ab (terminal_eq (all a ha).1 (all b hb).1 m)
  have sub : E ⊆ {a,b} := by
    intro p hp
    have z := third ij ne (.inl (all a ha).2.2.1) (.inl (all b hb).2.2.1)
      (.inl (all p hp).2.2.1) (conn a ha b hb) (conn a ha p hp)
    rcases z with z|z
    · exact mem_insert.mpr (.inl (terminal_eq (all p hp).1 (all a ha).1 z))
    exact mem_insert.mpr (.inr (mem_singleton.mpr (terminal_eq (all p hp).1 (all b hb).1 z)))
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

end
end V6.Joint
