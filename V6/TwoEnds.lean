import V6.RowStep
import V6.RowWin
import V6.RowStrategy
import V6.FanDegree

namespace V6.Row
variable {V : Type} [Fintype V] {D : ℕ} {K : Finset (Fin D)} {L : Sites V} {P : Color V D}
    {e a b c d m n o l : Fin D}

theorem rules : Rules V D where
  win := by
    rintro e a b c d m n o l ⟨K,L,P,H,_⟩
    exact H.win
  play := by
    rintro e a b c d m n o l p ⟨K,L,P,H,hm,hn,ho,hl⟩ ne hp
    have hk : p ∈ K := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact hm
      · exact hn
      · exact ho
      · exact hl
      · exact H.ke
      · exact H.ka
      · exact H.kb
      · exact H.kc
      · exact H.kd
    obtain ⟨Q,⟨g,hg⟩|g⟩ := H.step hk ne
    · exact .inl ⟨⟨K,L,Q,g,hm,hn,ho,hl⟩,hg⟩
    · exact .inr ⟨K,L,Q,g,hm,hn,ho,hl⟩

/-- Lemma 3.1. The strategy works for any palette containing the four
distinct missing colors. No lower bound of seven is needed. -/
theorem twoEnds
    (blank : ¬ P.adj L.x L.y) (ke : e ∈ K) (ka : a ∈ K)
    (kb : b ∈ K) (kc : c ∈ K) (kd : d ∈ K)
    (only : ∀ i ∈ K, i ≠ e → P.miss L.x i) (my : P.miss L.y e)
    (ea : P.edge L.y L.z a) (eb : P.edge L.z L.w b)
    (ec : P.edge L.w L.t c) (ed : P.edge L.w L.u d)
    (km : m ∈ K) (kn : n ∈ K) (ko : o ∈ K) (kl : l ∈ K)
    (mt : P.miss L.t m) (nt : P.miss L.t n) (ou : P.miss L.u o) (lu : P.miss L.u l)
    (mn : m ≠ n) (mo : m ≠ o) (ml : m ≠ l) (no : n ≠ o) (nl : n ≠ l) (ol : o ≠ l) :
    Completes K P L.x L.y := by
  by_contra h
  exact noBad rules mn mo ml no nl ol (V := V) (r0 := e) (r1 := a) (r2 := b) (r3 := c)
    (r4 := d) ⟨K,L,P,⟨blank,h,ke,ka,kb,kc,kd,only,my,ea,eb,ec,ed,mt,nt,ou,lu⟩,km,kn,ko,kl⟩

theorem lemma_3_1 {T U : Finset (Fin D)}
    (blank : ¬ P.adj L.x L.y) (ke : e ∈ K) (ka : a ∈ K)
    (kb : b ∈ K) (kc : c ∈ K) (kd : d ∈ K)
    (only : ∀ i ∈ K, i ≠ e → P.miss L.x i) (my : P.miss L.y e)
    (ea : P.edge L.y L.z a) (eb : P.edge L.z L.w b)
    (ec : P.edge L.w L.t c) (ed : P.edge L.w L.u d)
    (hT : T ⊆ K ∩ P.missing L.t) (hU : U ⊆ K ∩ P.missing L.u)
    (ct : T.card = 2) (cu : U.card = 2) (hd : Disjoint T U) :
    Completes K P L.x L.y := by
  obtain ⟨m,n,mn,rfl⟩ := Finset.card_eq_two.mp ct
  obtain ⟨o,l,ol,rfl⟩ := Finset.card_eq_two.mp cu
  have mt := Finset.mem_inter.mp (hT (show m ∈ ({m,n} : Finset _) by simp))
  have nt := Finset.mem_inter.mp (hT (show n ∈ ({m,n} : Finset _) by simp))
  have ou := Finset.mem_inter.mp (hU (show o ∈ ({o,l} : Finset _) by simp))
  have lu := Finset.mem_inter.mp (hU (show l ∈ ({o,l} : Finset _) by simp))
  simp only [Finset.disjoint_insert_left,Finset.mem_insert,Finset.mem_singleton,
    Finset.disjoint_singleton_left,not_or] at hd
  exact twoEnds blank ke ka kb kc kd only my ea eb ec ed mt.1 nt.1 ou.1 lu.1
    (Color.mem_missing.mp mt.2) (Color.mem_missing.mp nt.2)
    (Color.mem_missing.mp ou.2) (Color.mem_missing.mp lu.2) mn hd.1.1 hd.1.2 hd.2.1 hd.2.2 ol

end V6.Row
