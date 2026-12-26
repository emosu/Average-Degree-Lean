import V6.ArmsProgress
import V6.ArmsFinish
import V6.ArmsFour

/-! A direct proof of the four-arm lemma using a pair of the arms. -/
namespace V6.Arms
open Color
variable {V : Type} [Fintype V] {D : ℕ}

/-- The two selected arms suffice. No assumptions on the relative positions
of e and the four arm colors are needed. -/
theorem pair_rule : PairRule V D := by
  intro K P x y z w v t u a b d c f e s k bl ke hx hy ea eb ed ec ef cr J hj sub hm _ _ _ _ _
  by_contra hn
  have h : Bad V K a b d c f e J :=
    ⟨P,x,y,z,w,v,t,u,⟨s,bl,hn,ke,k.ka,k.kb,k.kd,k.kc,k.kf,hx,hy,ea,eb,ed,ec,ef,
      cr,hj,sub,hm⟩⟩
  have start : Ready V K False False := h.prepare k False.elim False.elim
  obtain ⟨A,B,D',C,F,E,I,H,L,hA,hE,_,ne,hB,hD⟩ := start.advance.rev.advance
  exact (H.toC L hE ne).finish L hA (hB trivial) (hD trivial)

/-- V6 Lemma 8.2, including coincident terminal vertices. -/
theorem lemma_8_2 {P : Color V D} {K J : Finset (Fin D)} {x y z : V}
    {e a : Fin D} {w t : Fin 4 → V} {b c : Fin 4 → Fin D}
    (H : Four K P x y z e a w t b c J) : Row.Completes K P x y :=
  fourArms pair_rule H

end V6.Arms

