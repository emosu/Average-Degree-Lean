import V6.RetainBase
import V6.RetainPick

/-! Section 5. The retained edges of a row, including those for which every
opening touches their color. -/
namespace V6.Row.Retain
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P B : Color V D} {x y z w t u : V}
  {F I O Q : Finset (Fin D)} {a e β g h : Fin D}

structure Terminal (P : Color V D) (x y z w t : V) (F : Finset (Fin D)) (g : Fin D) : Prop where
  xt : x ≠ t
  yt : y ≠ t
  zt : z ≠ t
  edge : P.edge w t g
  free : g ∉ F

def Survives (P : Color V D) (x y z w t : V) (a e β : Fin D)
    (F : Finset (Fin D)) (g : Fin D) : Prop :=
  ∀ B I O, Admit P B x y z w a e F I O → Padded P B x e β I O → g ∉ I ∪ O →
    7 ≤ (labels P B x w t F I O a e g).card

def retained (P : Color V D) (x y z w : V) (a e β : Fin D) (F : Finset (Fin D)) :=
  univ.filter fun g => ∃ t, Terminal P x y z w t F g ∧ Survives P x y z w t a e β F g

theorem mem_retained : g ∈ retained P x y z w a e β F ↔
    ∃ t, Terminal P x y z w t F g ∧ Survives P x y z w t a e β F g := by
  simp [retained]

theorem Terminal.discarded (t₀ : Terminal P x y z w t F g)
    (n : g ∉ retained P x y z w a e β F) :
    ∃ B I O, Admit P B x y z w a e F I O ∧ Padded P B x e β I O ∧ g ∉ I ∪ O ∧
      (labels P B x w t F I O a e g).card ≤ 6 := by
  have ns : ¬ Survives P x y z w t a e β F g :=
    fun s => n (mem_retained.mpr ⟨t,t₀,s⟩)
  unfold Survives at ns
  push_neg at ns
  obtain ⟨B,I,O,op,pd,ng,c⟩ := ns
  exact ⟨B,I,O,op,pd,ng,by omega⟩

theorem Terminal.ne_beta (t₀ : Terminal P x y z w t F g) (r : Base P x y z w a e β F) :
    g ≠ β := by
  rintro rfl
  exact t₀.zt (P.det (P.symm r.zw) t₀.edge)

theorem avoids_initial (r : Base P x y z w a e β F) (hg : g ∈ retained P x y z w a e β F) :
    g ∉ initial e β ∪ ∅ := by
  obtain ⟨_,t₀,_⟩ := mem_retained.mp hg
  unfold initial
  split <;> simp [t₀.ne_beta r]

structure Selected (P : Color V D) (x y z w : V) (a e β : Fin D)
    (F Q : Finset (Fin D)) : Prop where
  subset : Q ⊆ retained P x y z w a e β F
  size : Q.card ≤ 2
  initial : Ready P x e β → Q.card ≤ 1
  ordinary : ∀ g ∈ retained P x y z w a e β F, g ∉ Q → g ≠ a ∧ g ≠ e
  priority : ∀ g ∈ retained P x y z w a e β F, g ∉ Q → g ∉ P.missing x →
    ∀ c ∈ Q, c ∈ P.missing x → c = a ∨ c = e
  full : ∀ g ∈ retained P x y z w a e β F, g ∉ Q → Q.card = 2
  blocked : ∀ g ∈ retained P x y z w a e β F, g ∉ Q →
    ∀ B I O, Admit P B x y z w a e F I O → ¬ Disjoint Q (I ∪ O)

theorem Selected.outside (s : Selected P x y z w a e β F Q)
    (hg : g ∈ retained P x y z w a e β F) (ng : g ∉ Q) : ¬ Ready P x e β := by
  intro rd
  have := s.initial rd
  rw [s.full g hg ng] at this
  omega

theorem Selected.beta (s : Selected P x y z w a e β F Q) (r : Base P x y z w a e β F) :
    β ∉ Q := by
  intro m
  obtain ⟨_,t₀,_⟩ := mem_retained.mp (s.subset m)
  exact t₀.ne_beta r rfl

variable [Fintype V]

theorem unique (r : Base P x y z w a e β F) (op : Admit P B x y z w a e F I O)
    (pd : Padded P B x e β I O)
    (hg : g ∈ retained P x y z w a e β F) (hh : h ∈ retained P x y z w a e β F)
    (ng : g ∉ I ∪ O) (nh : h ∉ I ∪ O) : g = h := by
  by_contra neq
  obtain ⟨t,t₀,st⟩ := mem_retained.mp hg
  obtain ⟨u,u₀,su⟩ := mem_retained.mp hh
  have tu : t ≠ u := by
    rintro rfl
    exact neq (P.uniq t₀.edge u₀.edge)
  let L : Sites V := ⟨x,y,z,w,t,u,r.blank.ne,r.xz,r.xw,t₀.xt,u₀.xt,
    adj_ne ⟨_,r.yz⟩,r.yw,t₀.yt,u₀.yt,adj_ne ⟨_,r.zw⟩,t₀.zt,u₀.zt,
    adj_ne ⟨_,t₀.edge⟩,adj_ne ⟨_,u₀.edge⟩,tu⟩
  obtain ⟨b,bk,be⟩ := op.last
  have o : Opened P B L F I O a e b :=
    ⟨r.blank,r.forbid.1,r.forbid.2.1,r.my,op.stage,op.ma,op.me,be,
      mem_insert.mpr ((mem_insert.mp bk).imp_right fun i => mem_insert_of_mem i)⟩
  exact two_edges o (g := g) (h := h) ⟨t₀.edge,u₀.edge,ng,nh⟩ r.witness
    (st B I O op pd ng) (su B I O op pd nh)

theorem ready_size (r : Base P x y z w a e β F) (rd : Ready P x e β) :
    (retained P x y z w a e β F).card ≤ 1 := by
  refine card_le_one.mpr fun _ hg _ hh => unique r (r.ready_admit rd)
    (by simp [Padded,rd]) hg hh (avoids_initial r hg) (avoids_initial r hh)

/-- The priority rule picks at most two colors. Each further retained edge
is ordinary, and even an opening before padding cannot avoid the paid colors. -/
theorem row_choice (r : Base P x y z w a e β F) (hk : 13 ≤ (P.missing x).card) :
    ∃ Q, Selected P x y z w a e β F Q := by
  obtain ⟨Q,p⟩ := first_two (retained P x y z w a e β F) (P.missing x) a e
  have small (rd : Ready P x e β) := (card_le_card p.sub).trans (ready_size r rd)
  refine ⟨Q,p.sub,p.size,small,fun _ => p.ordinary,fun _ => p.priority,fun _ => p.two,?_⟩
  intro g hg ng B I O op dis
  have two := p.two hg ng
  have nr : ¬ Ready P x e β := fun rd => by have := small rd; omega
  obtain ⟨J,_,op',pd,dj⟩ := op.pad r hk nr p.size dis
  obtain ⟨c,d,hc,hd,ne⟩ := one_lt_card_iff.mp (show 1 < Q.card by omega)
  exact ne (unique r op' pd (p.sub hc) (p.sub hd) (disjoint_left.mp dj hc)
    (disjoint_left.mp dj hd))

end
end V6.Row.Retain