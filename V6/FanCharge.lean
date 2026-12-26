import V6.FanRates

/-! Two types of receiving vertices. A full vertex with one light
neighbor can take an additional charge from that neighbor. -/
namespace V6.Graph.FanRates
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {x y : V}

structure Range35 (G : Graph V) (D : ℕ) : Prop where
  crit : G.Critical D
  lo : 31 ≤ D
  hi : D ≤ 35

def charge (G : Graph V) (D : ℕ) (x y : V) : ℕ :=
  rate (G.deg x) + if y ∈ G.goodAt D x then extra (G.deg x) else 0

theorem Range35.lower (H : Range35 G D) (x : V) : 2 ≤ G.deg x := by
  obtain ⟨y,e⟩ := H.crit.neighbor x
  have := H.crit.val_degree (G.symm e)
  omega

theorem Range35.upper (H : Range35 G D) (x : V) : G.deg x ≤ 35 :=
  (H.crit.cap x).trans H.hi

theorem Range35.zero (H : Range35 G D) (hx : G.deg x = D) :
    rate (G.deg x) = 0 :=
  (single (H.lower x) (H.upper x)).2.2.2 (hx.symm ▸ H.lo)

theorem Range35.sent (H : Range35 G D) (x : V) :
    cost (G.deg x) ≤ ∑ y ∈ G.N x, charge G D x y := by
  have sub : G.goodAt D x ⊆ G.N x := filter_subset _ _
  unfold charge cost
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter]
  have eq : (G.N x).filter (fun y => y ∈ G.goodAt D x) = G.goodAt D x := by
    ext y
    rw [mem_filter]
    exact ⟨And.right,fun hy => ⟨sub hy,hy⟩⟩
  rw [eq, sum_const, smul_eq_mul]
  apply Nat.add_le_add_left
  by_cases h : G.deg x ≤ 10
  · exact Nat.mul_le_mul_right _ (H.crit.two_good H.lo h)
  · rw [((single (H.lower x) (H.upper x)).2.1 (lt_of_not_ge h)).2]
    simp

private theorem ordinary (H : Range35 G D) (y : V) :
    let R := ∑ v ∈ G.N y, rate (G.deg v)
    R ≤ 1149 ∧ 100 * G.p D y + R ≤ 1149 + cost (G.deg y) := by
  dsimp only
  obtain ⟨x,hx,maxx⟩ := exists_max_image (G.N y) (fun v => rate (G.deg v))
    (card_pos.mp (H.crit.deg_pos y))
  have e := G.symm (mem_N.mp hx)
  let F := (G.N y).filter (fun v => v ≠ x ∧ G.deg v = D)
  have hs : F ⊆ G.N y := filter_subset _ _
  have nz : ∑ v ∈ F, rate (G.deg v) = 0 :=
    sum_eq_zero (fun v hv => H.zero (mem_filter.mp hv).2.2)
  have bound : ∑ v ∈ G.N y, rate (G.deg v) ≤
      (G.deg x - 1 - G.p D y) * rate (G.deg x) := by
    rw [← sum_sdiff hs,nz,add_zero]
    have m := sum_le_card_nsmul (G.N y \ F) (fun v => rate (G.deg v))
      (rate (G.deg x)) (fun v hv => maxx v (mem_sdiff.mp hv).1)
    rw [smul_eq_mul] at m
    refine m.trans (Nat.mul_le_mul_right _ ?_)
    have n : (G.N y \ F).card + (G.p D x + 1) ≤ G.deg y :=
      (Nat.add_le_add_left (H.crit.val e) _).trans (card_sdiff_add_card_eq_card hs).le
    have := H.crit.cap x
    have := H.crit.cap y
    unfold p at *
    omega
  have lim := (single (H.lower x) (H.upper x)).1
  have coef : G.p D y ≤ 35 - G.deg y := Nat.sub_le_sub_right H.hi _
  have d := pair (H.lower y) (H.upper y) (H.lower x) (H.upper x) coef
    (H.crit.val_degree (G.symm e))
  exact ⟨bound.trans ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans lim),
    (Nat.add_le_add_left bound _).trans d⟩

private theorem distinguished (H : Range35 G D) (hx : G.deg x ≤ 10)
    (hy : y ∈ G.goodAt D x) : ∑ v ∈ G.N y, charge G D v y ≤ 1149 := by
  obtain ⟨ey,dy,special⟩ := mem_filter.mp hy
  have e := mem_N.mp ey
  have ex := mem_N.mpr (G.symm e)
  let F := (G.N y).filter (fun v => v ≠ x ∧ G.deg v = D)
  have hs : F ⊆ (G.N y).erase x := by
    intro v hv
    exact mem_erase.mpr ⟨(mem_filter.mp hv).2.1,(mem_filter.mp hv).1⟩
  have rt {v} (hv : v ∈ (G.N y).erase x) :
      charge G D v y = rate (G.deg v) ∧ rate (G.deg v) ≤ 114 := by
    have g := (single (H.lower v) (H.upper v)).2.1
      (special v (mem_erase.mp hv).2 (mem_erase.mp hv).1)
    exact ⟨by simp [charge,g.2],g.1⟩
  have z : ∑ v ∈ F, charge G D v y = 0 := by
    apply sum_eq_zero
    intro v hv
    exact (rt (hs hv)).1.trans (H.zero (mem_filter.mp hv).2.2)
  have b : ∑ v ∈ ((G.N y).erase x \ F), charge G D v y ≤ (G.deg x - 2) * 114 := by
    have m := sum_le_card_nsmul ((G.N y).erase x \ F) (fun v => charge G D v y) 114
      (fun v hv => (rt (mem_sdiff.mp hv).1).1.le.trans (rt (mem_sdiff.mp hv).1).2)
    rw [smul_eq_mul] at m
    refine m.trans (Nat.mul_le_mul_right _ ?_)
    have n : ((G.N y).erase x \ F).card + (G.p D x + 1) ≤ ((G.N y).erase x).card :=
      (Nat.add_le_add_left (H.crit.val e) _).trans (card_sdiff_add_card_eq_card hs).le
    rw [card_erase_of_mem ex, show (G.N y).card = G.deg y from rfl,dy,p] at n
    have := H.crit.cap x
    omega
  have cx : charge G D x y = rate (G.deg x) + extra (G.deg x) := by simp [charge, hy]
  rw [← add_sum_erase _ _ ex, ← sum_sdiff hs, z, add_zero, cx]
  exact (Nat.add_le_add_left b _).trans ((single (H.lower x) (H.upper x)).2.2.1 hx)

theorem Range35.received (H : Range35 G D) (y : V) :
    let R := ∑ v ∈ G.N y, charge G D v y
    R ≤ 1149 ∧ 100 * G.p D y + R ≤ 1149 + cost (G.deg y) := by
  dsimp only
  by_cases h : ∃ x, G.deg x ≤ 10 ∧ y ∈ G.goodAt D x
  · obtain ⟨x,hx,hy⟩ := h
    have b := distinguished H hx hy
    have p0 : G.p D y = 0 := by rw [p, (mem_filter.mp hy).2.1, Nat.sub_self]
    exact ⟨b,by rw [p0,mul_zero,zero_add]; exact b.trans (Nat.le_add_right _ _)⟩
  · have eq : (∑ v ∈ G.N y, charge G D v y) = ∑ v ∈ G.N y, rate (G.deg v) := by
      apply sum_congr rfl
      intro v _
      unfold charge
      by_cases hv : G.deg v ≤ 10
      · rw [if_neg (fun g => h ⟨v,hv,g⟩),add_zero]
      · simp [((single (H.lower v) (H.upper v)).2.1 (lt_of_not_ge hv)).2]
    rw [eq]
    exact ordinary H y

end
end V6.Graph.FanRates
