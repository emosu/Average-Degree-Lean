import V6.Row

namespace V6.Row

variable {V : Type} {D : ℕ} {e a b c d m n o l p : Fin D}

/-- Counterexample with two ordered pairs of missing colors. -/
def Bad (V : Type) (e a b c d m n o l : Fin D) : Prop :=
  ∃ (K : Finset (Fin D)) (L : Sites V) (P : Color V D),
    State K L P e a b c d m n o l ∧ m ∈ K ∧ n ∈ K ∧ o ∈ K ∧ l ∈ K

def Sites.reverse (L : Sites V) : Sites V :=
  ⟨L.x,L.y,L.z,L.w,L.u,L.t,L.xy,L.xz,L.xw,L.xu,L.xt,L.yz,L.yw,L.yu,L.yt,L.zw,L.zu,
    L.zt,L.wu,L.wt,L.tu.symm⟩

theorem Bad.rev (h : Bad V e a b c d m n o l) : Bad V e a b d c o l m n := by
  obtain ⟨K,L,P,H,km,kn,ko,kl⟩ := h
  exact ⟨K,L.reverse,P,⟨H.blank,H.blocked,H.ke,H.ka,H.kb,H.kd,H.kc,H.only,H.my,H.ea,H.eb,
    H.ed,H.ec,H.ou,H.lu,H.mt,H.nt⟩,ko,kl,km,kn⟩

theorem Bad.flipT (h : Bad V e a b c d m n o l) : Bad V e a b c d n m o l := by
  obtain ⟨K,L,P,H,km,kn,ko,kl⟩ := h
  exact ⟨K,L,P,⟨H.blank,H.blocked,H.ke,H.ka,H.kb,H.kc,H.kd,H.only,H.my,H.ea,H.eb,
    H.ec,H.ed,H.nt,H.mt,H.ou,H.lu⟩,kn,km,ko,kl⟩

theorem Bad.flipU (h : Bad V e a b c d m n o l) : Bad V e a b c d m n l o := by
  obtain ⟨K,L,P,H,km,kn,ko,kl⟩ := h
  exact ⟨K,L,P,⟨H.blank,H.blocked,H.ke,H.ka,H.kb,H.kc,H.kd,H.only,H.my,H.ea,H.eb,
    H.ec,H.ed,H.mt,H.nt,H.lu,H.ou⟩,km,kn,kl,ko⟩

theorem Bad.legal (h : Bad V e a b c d m n o l) :
    e ≠ a ∧ a ≠ b ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ c ≠ m ∧ c ≠ n ∧ d ≠ o ∧ d ≠ l := by
  obtain ⟨K,L,P,H,_⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro rfl; exact H.my ⟨_,H.ea⟩
  · rintro rfl; exact L.yw (P.det (P.symm H.ea) H.eb)
  · rintro rfl; exact L.zt (P.det (P.symm H.eb) H.ec)
  · rintro rfl; exact L.zu (P.det (P.symm H.eb) H.ed)
  · rintro rfl; exact L.tu (P.det H.ec H.ed)
  · rintro rfl; exact H.mt ⟨_,P.symm H.ec⟩
  · rintro rfl; exact H.nt ⟨_,P.symm H.ec⟩
  · rintro rfl; exact H.ou ⟨_,P.symm H.ed⟩
  · rintro rfl; exact H.lu ⟨_,P.symm H.ed⟩

/-- The two local operations whose concrete proofs are RowStep and RowWin. -/
structure Rules (V : Type) (D : ℕ) : Prop where
  win : ∀ {e a b c d m n o l : Fin D}, Bad V e a b c d m n o l →
    e = b → (b = m ∨ b = n) → (a = c ∨ (a = d ∧ (c = o ∨ c = l))) → False
  play : ∀ {e a b c d m n o l : Fin D} (p : Fin D), Bad V e a b c d m n o l →
    e ≠ p → p ∈ [m,n,o,l,e,a,b,c,d] →
    (Bad V p (Equiv.swap e p a) b c d m n o l ∧ ¬ (e = b ∧ p = a)) ∨
    Bad V p (Equiv.swap e p a) (Equiv.swap e p b) (Equiv.swap e p c) (Equiv.swap e p d) m n o l

end V6.Row
