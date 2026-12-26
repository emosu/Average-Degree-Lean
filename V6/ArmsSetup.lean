import V6.ArmsBase
import V6.RowWin

/-! The five-edge deletion for the two selected arms. Both terminal
colors are absent at both terminals after deletion, even if t = u. -/
namespace V6.Arms
open Color Row
variable {V : Type} {D : ℕ} {P : Color V D} {K : Finset (Fin D)}
  {x y z w v t u : V} {a b d c f : Fin D}

theorem setup (s : Sites x y z w v t u) (k : Palette K a b d c f)
    (bl : ¬ P.adj x y) (h : ¬ Row.Completes K P x y)
    (only : ∀ i ∈ K, i ≠ c → P.miss x i) (my : P.miss y c)
    (ea : P.edge y z a) (eb : P.edge z w b) (ed : P.edge z v d)
    (ec : P.edge w t c) (ef : P.edge v u f)
    (ta : P.miss t a) (tb : P.miss t b) (td : P.miss t d)
    (ua : P.miss u a) (ub : P.miss u b) (ud : P.miss u d)
    (cross : t = u ∨ (P.miss t f ∧ P.miss u c)) :
    ∃ Q : Color V D, EndState K Q x y z w v t u a b d c f ∧
      Q.miss x a ∧ Q.miss x b ∧ Q.miss x d ∧ Q.miss x f ∧
      Q.miss y a ∧ Q.miss y c ∧ Q.miss z a ∧ Q.miss z b ∧ Q.miss z d ∧
      Q.miss w b ∧ Q.miss w c ∧ Q.miss v d ∧ Q.miss v f := by
  let P1 := P.cut y z
  let P2 := P1.cut z w
  let P3 := P2.cut z v
  let P4 := P3.cut w t
  let P5 := P4.cut v u
  have E2 : P1.edge z w b :=
    ⟨eb, fun h' => h'.elim (fun g => s.yz g.1.symm) (fun g => s.yw g.1.symm)⟩
  have E3 : P2.edge z v d :=
    ⟨⟨ed, fun h' => h'.elim (fun g => s.yz g.1.symm) (fun g => s.yv g.1.symm)⟩,
      fun h' => h'.elim (fun g => s.wv g.2.symm) (fun g => s.zv g.1.symm)⟩
  have E4 : P3.edge w t c :=
    ⟨⟨⟨ec, fun h' => h'.elim (fun g => s.yw g.1.symm) (fun g => s.yt g.1.symm)⟩,
      fun h' => h'.elim (fun g => s.zw g.1.symm) (fun g => s.zt g.1.symm)⟩,
      fun h' => h'.elim (fun g => s.zw g.1.symm) (fun g => s.zt g.1.symm)⟩
  have E5 : P4.edge v u f :=
    ⟨⟨⟨⟨ef, fun h' => h'.elim (fun g => s.yv g.1.symm) (fun g => s.yu g.1.symm)⟩,
      fun h' => h'.elim (fun g => s.zv g.1.symm) (fun g => s.zu g.1.symm)⟩,
      fun h' => h'.elim (fun g => s.zv g.1.symm) (fun g => s.zu g.1.symm)⟩,
      fun h' => h'.elim (fun g => s.wv g.1.symm) (fun g => s.wu g.1.symm)⟩
  have lift {r i} (m : P.miss r i) : P5.miss r i :=
    cut_preserve (cut_preserve (cut_preserve (cut_preserve (cut_preserve m))))
  have tc : P5.miss t c := cut_preserve (cut_left E4)
  have uf : P5.miss u f := cut_left E5
  have tf : P5.miss t f := cross.elim (fun g => g.symm ▸ uf) (fun g => lift g.1)
  have uc : P5.miss u c := cross.elim (fun g => g ▸ tc) (fun g => lift g.2)
  refine ⟨P5, ⟨?_, lift ta, lift tb, lift td, tc, tf, lift ua, lift ub, lift ud, uc, uf⟩,
    lift (only a k.ka k.ac), lift (only b k.kb k.bc),
    lift (only d k.kd k.dc), lift (only f k.kf k.cf.symm),
    cut_preserve (cut_preserve (cut_preserve (cut_preserve (cut_miss ea)))), lift my,
    cut_preserve (cut_preserve (cut_preserve (cut_preserve (cut_left ea)))),
    cut_preserve (cut_preserve (cut_preserve (cut_miss E2))),
    cut_preserve (cut_preserve (cut_miss E3)),
    cut_preserve (cut_preserve (cut_preserve (cut_left E2))),
    cut_preserve (cut_miss E4), cut_preserve (cut_preserve (cut_left E3)), cut_miss E5⟩
  intro Q H M i j r l o n ki kj kr kl ko kn ij jr jl rl ro ln on'
    xi yi yj zj zr wr zl vl wo to' vn un
  obtain ⟨A, ga, ra⟩ := restore E5 k.kf kn ⟨H,M⟩ vn un
  obtain ⟨B, gb, rb⟩ := restore E4 k.kc ko ga
    (ra wo (.inl on')) (ra to' (.inl on'))
  obtain ⟨C, gc, rc⟩ := restore E3 k.kd kl gb
    (rb (ra zl (.inl ln)) (.inr ⟨s.zw,s.zt⟩))
    (rb (ra vl (.inl ln)) (.inr ⟨s.wv.symm,s.vt⟩))
  obtain ⟨E, ge, re⟩ := restore E2 k.kb kr gc
    (rc (rb (ra zr (.inr ⟨s.zv,s.zu⟩)) (.inl ro)) (.inl rl))
    (rc (rb (ra wr (.inr ⟨s.wv,s.wu⟩)) (.inl ro)) (.inl rl))
  obtain ⟨F, gf, rf⟩ := restore ea k.ka kj ge
    (re (rc (rb (ra yj (.inr ⟨s.yv,s.yu⟩)) (.inr ⟨s.yw,s.yt⟩)) (.inl jl)) (.inl jr))
    (re (rc (rb (ra zj (.inr ⟨s.zv,s.zu⟩)) (.inr ⟨s.zw,s.zt⟩)) (.inl jl)) (.inl jr))
  exact h (Row.close gf s.xy bl
    (rf (re (rc (rb (ra xi (.inr ⟨s.xv,s.xu⟩)) (.inr ⟨s.xw,s.xt⟩))
      (.inr ⟨s.xz,s.xv⟩)) (.inr ⟨s.xz,s.xw⟩)) (.inl ij))
    (rf (re (rc (rb (ra yi (.inr ⟨s.yv,s.yu⟩)) (.inr ⟨s.yw,s.yt⟩))
      (.inr ⟨s.yz,s.yv⟩)) (.inr ⟨s.yz,s.yw⟩)) (.inl ij)) ki)

end V6.Arms

