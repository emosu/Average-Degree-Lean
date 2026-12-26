import V6.ForkRule

namespace V6.Fork
open Arms
open Color Row
variable {V : Type} {D : ℕ} {P : Color V D} {K J : Finset (Fin D)}
  {x y z w v t u : V} {a b d c f e p : Fin D}

/-- Two selected arms with at least three common missing colors. In the intermediate
states, neither of the last two edges changes color. -/
structure State (K : Finset (Fin D)) (P : Color V D) (x y z w v t u : V)
    (a b d c f e : Fin D) (J : Finset (Fin D)) : Prop where
  sites : Sites x y z w v t u
  blank : ¬ P.adj x y
  blocked : ¬ Completes K P x y
  ke : e ∈ K
  ka : a ∈ K
  kb : b ∈ K
  kd : d ∈ K
  kc : c ∈ K
  kf : f ∈ K
  only : ∀ i ∈ K, i ≠ e → P.miss x i
  my : P.miss y e
  ea : P.edge y z a
  eb : P.edge z w b
  ed : P.edge z v d
  ec : P.edge w t c
  ef : P.edge v u f
  cross : c = f ∨ t = u ∨ (P.miss t f ∧ P.miss u c)
  small : 4 ≤ J.card ∨ ∀ i ∈ K, P.miss t i ∨ P.miss u i
  size : 3 ≤ J.card
  sub : J ⊆ K
  absent : ∀ i ∈ J, P.miss t i ∧ P.miss u i

def Bad (V : Type) (K : Finset (Fin D)) (a b d c f e : Fin D) (J : Finset (Fin D)) :=
  ∃ (P : Color V D) (x y z w v t u : V), State K P x y z w v t u a b d c f e J

theorem Bad.rev (h : Bad V K a b d c f e J) : Bad V K a d b f c e J := by
  obtain ⟨P,x,y,z,w,v,t,u,H⟩ := h
  let s := H.sites
  exact ⟨P,x,y,z,v,w,u,t,⟨⟨s.xy,s.xz,s.xv,s.xw,s.xu,s.xt,s.yz,s.yv,s.yw,s.yu,s.yt,
    s.zv,s.zw,s.zu,s.zt,s.wv.symm,s.vu,s.vt,s.wu,s.wt⟩,H.blank,H.blocked,H.ke,
    H.ka,H.kd,H.kb,H.kf,H.kc,H.only,H.my,H.ea,H.ed,H.eb,H.ef,H.ec,
    H.cross.imp Eq.symm (fun g => g.imp Eq.symm And.symm),
    H.small.imp_right (fun g i hi => (g i hi).symm),H.size,H.sub, fun i hi => (H.absent i hi).symm⟩⟩

theorem Bad.key (h : Bad V K a b d c f e J) :
    a ≠ e ∧ b ≠ c ∧ c ∉ J ∧ f ∉ J ∧
    e ∈ K ∧ a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ J ⊆ K := by
  obtain ⟨P,x,y,z,w,v,t,u,H⟩ := h
  exact ⟨fun eq => H.my ⟨_,eq ▸ H.ea⟩,fun eq =>
    H.sites.zt (P.det (eq ▸ P.symm H.eb) H.ec),
    fun g => (H.absent _ g).1 ⟨_,P.symm H.ec⟩,fun g => (H.absent _ g).2 ⟨_,P.symm H.ef⟩,
    H.ke,H.ka,H.kb,H.kc,H.sub⟩

theorem Bad.distinct (h : Bad V K a b d c f e J) :
    a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  obtain ⟨P,x,y,z,w,v,t,u,H⟩ := h
  exact ⟨fun g => H.sites.yw (P.det (g ▸ P.symm H.ea) H.eb),
    fun g => H.sites.yv (P.det (g ▸ P.symm H.ea) H.ed),
    fun g => H.sites.wv (P.det (g ▸ H.eb) H.ed)⟩

variable [Fintype V]

theorem State.step (H : State K P x y z w v t u a b d c f e J)
    (hp : p ∈ K) (hne : e ≠ p) (ht : P.miss t e ∨ P.miss t p) (hu : P.miss u e ∨ P.miss u p) :
    (Bad V K (Equiv.swap e p a) b d c f p J ∧ p ≠ a) ∨
      Bad V K (Equiv.swap e p a) (Equiv.swap e p b) (Equiv.swap e p d) c f p J := by
  let s := H.sites
  have hx := H.only p hp hne.symm
  have hl := step_link s.xy H.blank H.blocked H.ke hp hx H.my
  let Q := P.change e p x
  have blank : ¬ Q.adj x y := fun g => H.blank (change_adj.mp g)
  have blocked : ¬ Completes K Q x y :=
    (keeps_change H.ke hp P x).transport (fun _ _ => change_adj) H.blocked
  have only : ∀ i ∈ K, i ≠ p → Q.miss x i := by
    intro i hi hn
    unfold Q
    rw [change_miss, if_pos (show P.link e p x x from .refl)]
    apply H.only _ (step_mem H.ke hp hi)
    intro hi'
    have he := congrArg (Equiv.swap e p) hi'
    exact hn (by simpa using he)
  have my : Q.miss y p := by
    unfold Q
    rw [change_miss, if_pos hl, Equiv.swap_apply_right]
    exact H.my
  have ea : Q.edge y z (Equiv.swap e p a) := by
    unfold Q
    rw [change_edge, if_pos hl, Equiv.swap_apply_self]
    exact H.ea
  have oldt : ¬ P.link e p x t :=
    Mask.exclude hne hl s.xy s.xt s.yt (.inr hx) (.inl H.my)
      ht
  have oldu : ¬ P.link e p x u :=
    Mask.exclude hne hl s.xy s.xu s.yu (.inr hx) (.inl H.my)
      hu
  have ec : Q.edge w t c := Q.symm (by
    unfold Q
    rw [change_edge, if_neg oldt]
    exact P.symm H.ec)
  have ef : Q.edge v u f := Q.symm (by
    unfold Q
    rw [change_edge, if_neg oldu]
    exact P.symm H.ef)
  have cr : c = f ∨ t = u ∨ (Q.miss t f ∧ Q.miss u c) :=
    H.cross.imp_right fun g => g.imp_right fun h => ⟨Mask.away h.1 oldt,Mask.away h.2 oldu⟩
  have sm : 4 ≤ J.card ∨ ∀ i ∈ K, Q.miss t i ∨ Q.miss u i :=
    H.small.imp_right fun g i hi => (g i hi).imp (fun h => Mask.away h oldt) (fun h => Mask.away h oldu)
  have ab : ∀ i ∈ J, Q.miss t i ∧ Q.miss u i :=
    fun i hi => ⟨Mask.away (H.absent i hi).1 oldt, Mask.away (H.absent i hi).2 oldu⟩
  by_cases hz : P.link e p x z
  · right
    refine ⟨Q,x,y,z,w,v,t,u,⟨s,blank,blocked,hp,step_mem H.ke hp H.ka,
      step_mem H.ke hp H.kb,step_mem H.ke hp H.kd,H.kc,H.kf,only,my,ea,?_,?_,ec,ef,
      cr,sm,H.size,H.sub,ab⟩⟩
    · unfold Q
      rw [change_edge, if_pos hz, Equiv.swap_apply_self]
      exact H.eb
    · unfold Q
      rw [change_edge, if_pos hz, Equiv.swap_apply_self]
      exact H.ed
  · left
    refine ⟨⟨Q,x,y,z,w,v,t,u,⟨s,blank,blocked,hp,step_mem H.ke hp H.ka,
      H.kb,H.kd,H.kc,H.kf,only,my,ea,?_,?_,ec,ef,cr,sm,H.size,H.sub,ab⟩⟩,
      fun he => hz (hl.tail (Or.inr (he.symm ▸ H.ea)))⟩
    · unfold Q
      rw [change_edge, if_neg hz]
      exact H.eb
    · unfold Q
      rw [change_edge, if_neg hz]
      exact H.ed

theorem Bad.move (h : Bad V K a b d c f e J)
    (hp : p ∈ K) (hne : e ≠ p) (hj : e ∈ J ∨ p ∈ J) :
    (Bad V K (Equiv.swap e p a) b d c f p J ∧ p ≠ a) ∨
      Bad V K (Equiv.swap e p a) (Equiv.swap e p b) (Equiv.swap e p d) c f p J := by
  obtain ⟨P,x,y,z,w,v,t,u,H⟩ := h
  exact H.step hp hne (hj.imp (fun h => (H.absent _ h).1) (fun h => (H.absent _ h).1))
    (hj.imp (fun h => (H.absent _ h).2) (fun h => (H.absent _ h).2))

end V6.Fork
