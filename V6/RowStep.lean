import V6.Row

/-!
A step of Lemma 3.1. The obstruction to completion persists after a
two-color interchange, because this interchange changes only colors in K.
-/
namespace V6.Row
open Color
variable {V : Type} {D : ℕ} {K : Finset (Fin D)} {L : Sites V} {P Q : Color V D}
  {e a b c d m n o l p : Fin D} {x y t : V}

theorem Keeps.trans {R : Color V D} (h : Keeps K P Q) (g : Keeps K Q R) :
    Keeps K P R := fun r s i hi => (g r s i hi).trans (h r s i hi)

theorem Keeps.transport (h : Keeps K P Q) (ha : ∀ r s, Q.adj r s ↔ P.adj r s)
    (hb : ¬ Completes K P x y) : ¬ Completes K Q x y := by
  rintro ⟨R, hr, hk⟩
  apply hb
  refine ⟨R, fun r s => ?_, h.trans hk⟩
  rw [hr, aug, aug, ha]

theorem keeps_change (he : e ∈ K) (hp : p ∈ K) (P : Color V D) (x : V) :
    Keeps K P (P.change e p x) := by
  intro r s i hi
  have hi₁ : i ≠ e := fun h => hi (h.symm ▸ he)
  have hi₂ : i ≠ p := fun h => hi (h.symm ▸ hp)
  rw [change_edge, Equiv.swap_apply_of_ne_of_ne hi₁ hi₂, ite_self]

theorem fillable (hne : x ≠ y) (hn : ¬ P.adj x y)
    (he : e ∈ K) (hx : P.miss x e) (hy : P.miss y e) : Completes K P x y := by
  refine ⟨fill hne hn hx hy, fun _ _ => fill_adj hne hn hx hy, ?_⟩
  intro r s i hi
  constructor
  · rintro (h | ⟨_,rfl⟩)
    · exact h
    · exact (hi he).elim
  · exact fun h => Or.inl h

theorem step_link (hne : x ≠ y) (hn : ¬ P.adj x y) (hb : ¬ Completes K P x y)
    (he : e ∈ K) (hp : p ∈ K) (hx : P.miss x p) (hy : P.miss y e) :
    P.link e p x y := by
  by_contra h
  have h' := (keeps_change he hp P x).transport (fun _ _ => change_adj) hb
  apply h' (fillable hne (fun a => hn (change_adj.mp a)) he ?_ ?_)
  · rw [change_miss, if_pos (show P.link e p x x from .refl), Equiv.swap_apply_left]
    exact hx
  · rwa [change_miss, if_neg h]

theorem step_mem (he : e ∈ K) (hp : p ∈ K) (ha : a ∈ K) : Equiv.swap e p a ∈ K := by
  by_cases h : a = e
  · simpa [h] using hp
  by_cases g : a = p
  · simpa [g] using he
  rw [Equiv.swap_apply_of_ne_of_ne h g]
  exact ha

theorem step_preserves [Fintype V] (hne : e ≠ p) (hxy : x ≠ y)
    (hx : P.miss x p) (hy : P.miss y e) (hl : P.link e p x y)
    (hxt : x ≠ t) (hyt : y ≠ t) (ht : P.miss t m) :
    (P.change e p x).miss t m := by
  rw [change_miss]
  by_cases h : m = e ∨ m = p
  · have hm : P.miss t e ∨ P.miss t p := by
      rcases h with rfl | rfl
      · exact Or.inl ht
      · exact Or.inr ht
    have hn : ¬ P.link e p x t := fun g =>
      (third hne hxy (.inr hx) (.inl hy) hm hl g).elim hxt.symm hyt.symm
    rwa [if_neg hn]
  · push_neg at h
    rwa [Equiv.swap_apply_of_ne_of_ne h.1 h.2, ite_self]

theorem State.step [Fintype V] (h : State K L P e a b c d m n o l)
    (hp : p ∈ K) (hne : e ≠ p) :
    ∃ Q : Color V D, (State K L Q p (Equiv.swap e p a) b c d m n o l ∧ ¬ (e = b ∧ p = a)) ∨
      State K L Q p (Equiv.swap e p a) (Equiv.swap e p b) (Equiv.swap e p c)
        (Equiv.swap e p d) m n o l := by
  have hx := h.only p hp hne.symm
  have hl := step_link L.xy h.blank h.blocked h.ke hp hx h.my
  let Q := P.change e p L.x
  have blank : ¬ Q.adj L.x L.y := fun g => h.blank (change_adj.mp g)
  have blocked : ¬ Completes K Q L.x L.y :=
    (keeps_change h.ke hp P L.x).transport (fun _ _ => change_adj) h.blocked
  have only : ∀ i ∈ K, i ≠ p → Q.miss L.x i := by
    intro i hi hn
    unfold Q
    rw [change_miss,
      if_pos (show P.link e p L.x L.x from .refl)]
    apply h.only _ (step_mem h.ke hp hi)
    intro hi'
    have he := congrArg (Equiv.swap e p) hi'
    exact hn (by simpa using he)
  have my : Q.miss L.y p := by
    unfold Q
    rw [change_miss, if_pos hl, Equiv.swap_apply_right]
    exact h.my
  have ea : Q.edge L.y L.z (Equiv.swap e p a) := by
    unfold Q
    rw [change_edge, if_pos hl, Equiv.swap_apply_self]
    exact h.ea
  have mt := step_preserves hne L.xy hx h.my hl L.xt L.yt h.mt
  have nt := step_preserves hne L.xy hx h.my hl L.xt L.yt h.nt
  have ou := step_preserves hne L.xy hx h.my hl L.xu L.yu h.ou
  have lu := step_preserves hne L.xy hx h.my hl L.xu L.yu h.lu
  refine ⟨Q, ?_⟩
  by_cases hw : P.link e p L.x L.w
  · right
    refine ⟨blank,blocked,hp,step_mem h.ke hp h.ka, step_mem h.ke hp h.kb,
      step_mem h.ke hp h.kc, step_mem h.ke hp h.kd,only,my,ea,?_,?_,?_,mt,nt,ou,lu⟩
    · apply Q.symm
      unfold Q
      rw [change_edge, if_pos hw, Equiv.swap_apply_self]
      exact P.symm h.eb
    · unfold Q
      rw [change_edge, if_pos hw, Equiv.swap_apply_self]
      exact h.ec
    · unfold Q
      rw [change_edge, if_pos hw, Equiv.swap_apply_self]
      exact h.ed
  · left
    refine ⟨⟨blank,blocked,hp,step_mem h.ke hp h.ka,h.kb,h.kc,h.kd,only,my,ea,
      ?_,?_,?_,mt,nt,ou,lu⟩, ?_⟩
    · apply Q.symm
      unfold Q
      rw [change_edge, if_neg hw]
      exact P.symm h.eb
    · unfold Q
      rw [change_edge, if_neg hw]
      exact h.ec
    · unfold Q
      rw [change_edge, if_neg hw]
      exact h.ed
    · rintro ⟨hb,ha⟩
      apply hw
      exact (hl.tail (Or.inr (ha.symm ▸ h.ea))).tail (Or.inl (hb.symm ▸ h.eb))

end V6.Row
