import V6.JointNonGraph
import V6.JointOffer

/-! Nonregular edges admitting a relabeling of the terminal. Weight is
indexed by the terminal but a nonregular edge is stored by (v,g). -/
namespace V6.Joint
open Color Graph Graph.Chain Real Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P Q : Color V D} {x y u v w t : V}
  {R I : Finset (Fin D)} {a g e i : Fin D}

variable {d : Fin D} {n : ℕ}

omit [Fintype V] in
theorem reassign_of_offer (hi : i ∈ R ∩ P.missing x)
    (ga : g ∉ P.missing x) (aa : a ∉ P.missing x)
    (da : d ∉ P.missing x) (ne : d ≠ g) (na : d ≠ a)
    (offer : Offer P x t d i true j n) (hn : 2 ≤ n) : Reassign P x t R a g := by
  obtain ⟨B,K,ds,_,out,mv,m⟩ := offer {a,g} (card_le_two.trans hn)
  refine reassign_of_off hi mv ?_ m
  intro c hc
  rcases mem_insert.mp hc with rfl|h
  · exact ⟨fun eq => aa (eq ▸ (mem_inter.mp hi).2),
      fun eq => ga (eq ▸ (mem_inter.mp hi).2),.inl rfl⟩
  rcases mem_insert.mp h with rfl|h
  · exact ⟨na,ne,.inr da⟩
  have nc := disjoint_right.mp ds h
  simp only [mem_insert,mem_singleton,not_or] at nc
  exact ⟨nc.1,nc.2,.inr (out rfl _ h)⟩

def nonEdges (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (I : Finset (Fin D)) (j : ℕ) : Finset (V × Fin D) :=
  univ.filter fun p => p.1 ∈ primed G P x y e true I j ∧ p.2 ≠ e ∧ p.2 ∉ P.missing x ∧
    ¬ regular P x y p.1 true I j p.2 ∧ ∃ t a, t ≠ x ∧ P.edge p.1 t p.2 ∧
      P.edge x p.1 a ∧ Reassign P x t (P.missing x \ I) a p.2

namespace Image

def edgePay (G : Graph V) (L : V → ℝ) (P : Color V D) (v : V) (g : Fin D) : ℝ :=
  if Tp G D v ≤ log D then ∑ t ∈ G.N v, if P.edge v t g then L t else 0 else 0

theorem edge_eq (L : V → ℝ) (small : Tp G D v ≤ log D) (ht : t ∈ G.N v)
    (vt : P.edge v t g) : edgePay G L P v g = L t := by
  rw [edgePay,if_pos small,sum_eq_single_of_mem t ht,if_pos vt]
  exact fun u _ ut => if_neg fun vu => ut (P.det vu vt)

theorem edge_pos (G : Graph V) (P : Color V D) (L : V → ℝ) (pos : ∀ t, 0 ≤ L t)
    (v : V) (g : Fin D) : 0 ≤ edgePay G L P v g := by
  unfold edgePay
  split
  · refine sum_nonneg fun _ _ => ?_
    split
    · exact pos _
    · exact le_rfl
  · exact le_rfl

theorem edge_cap (P : Color V D) (hd : 2 ≤ D) (L : V → ℝ) (pos : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ G.p D t) (v : V) :
    (∑ g, edgePay G L P v g) ≤ (D:ℝ)*log D := by
  by_cases small : Tp G D v ≤ log D
  case neg => simpa [edgePay,small] using mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (log_nn hd)
  simp only [edgePay,if_pos small]
  rw [sum_comm,mul_comm]
  refine le_trans (b := ∑ t ∈ G.N v, (G.p D t:ℝ)) ?_
    ((div_le_iff₀ (by exact_mod_cast (show 0 < D by omega) : (0:ℝ) < D)).mp small)
  refine sum_le_sum fun t _ => le_trans ?_ (cap t)
  have one : (univ.filter (P.edge v t)).card ≤ 1 :=
    card_le_one.mpr fun _ a _ b => P.uniq (mem_filter.mp a).2 (mem_filter.mp b).2
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (pos t) (by exact_mod_cast one)

theorem edge_send (h : G.Critical D) (f : Frame G P x y)
    (isub : I ⊆ P.missing x) (L : V → ℝ) (Q : Space P x y) (p : V × Fin D)
    (hp : p ∈ nonEdges G Q.val x y e I j) :
    ∃ u a i, Nonregular Q.val x y u p.1 (P.missing x \ I) a p.2 i ∧
      edgePay G L Q.val p.1 p.2 ≤ edgePay G L (Q.val.sweep x i p.2) p.1 p.2 := by
  obtain ⟨hv,ne,co,nr,t,a,tx,vt,xv,can⟩ := (mem_filter.mp hp).2
  have na : p.2 ≠ a := by
    intro eq
    exact tx (Q.val.det (eq ▸ vt) (Q.val.symm xv))
  have b := LowSquare.sample f Q
  have A : Q.val.missing x = P.missing x := by
    ext c
    exact mem_missing.trans ((Q.property.2.1 c).trans mem_missing.symm)
  obtain ⟨_,u,i,s⟩ := irregular b.B (by rw [A]; exact isub) hv xv na ne co nr
  have after := s.keep_edge b.B ((b.deg _).le.trans (h.cap _)) vt can
  rw [A] at s
  have small := ((mem_filter.mp hv).2 rfl).2
  have ht : t ∈ G.N p.1 := mem_N.mpr ((b.E _ _).mp (.inl ⟨_,vt⟩))
  exact ⟨u,a,i,s,by rw [edge_eq L small ht vt,edge_eq L small ht after]⟩

end Image

theorem nonEdges_mean (h : G.Critical D) (f : Frame G P x y) (hd : 2 ≤ D)
    (isub : I ⊆ P.missing x) (good : (∑ v ∈ G.N y, (G.p D v:ℝ)) ≤ (D:ℝ)*log D)
    (e : Fin D) (j : ℕ) (L : V → ℝ) (pos : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ G.p D t) :
    mean (fun Q : Space P x y => ∑ p ∈ nonEdges G Q.val x y e I j,
      Image.edgePay G L Q.val p.1 p.2) ≤
      (D:ℝ)*log D * (((P.missing x).card:ℝ)*(log D + 13*√(D:ℝ))) :=
  Image.expectation f.B hd f.E good (P.missing x \ I)
    (fun Q => nonEdges G Q.val x y e I j) (fun Q p => Image.edgePay G L Q.val p.1 p.2)
    (Image.edgePay G L) ((D:ℝ)*log D) (mul_nonneg (Nat.cast_nonneg _) (Image.log_nn hd))
    (fun Q => Image.edge_pos G Q.val L pos) (fun Q => Image.edge_cap Q.val hd L pos cap)
    (Image.edge_send h f isub L)

end
end V6.Joint