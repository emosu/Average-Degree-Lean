import V6.DOSecond
import V6.PrepTest

/-! Table losses for a fixed coloring. Different tests may use different
protected sets and have different permitted special colors. The set of
terminals below contains the losses for every such restricted list. -/
namespace V6.DCount.Direct
open Color Finset Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x w t : V}
    {g d i j c : Fin D} {H K S : Finset (Fin D)}

def bad (P : Color V D) (x : V) (g d i : Fin D) (S : Finset (Fin D)) : Finset V :=
  univ.filter fun t => t ≠ x ∧ P.miss t d ∧ ∃ w H K, P.edge w t g ∧
    g ∉ H ∧ d ∉ H ∧ Disjoint S H ∧ ¬ Test P x w t H K g d i S

def hit (P : Color V D) (x : V) (c i : Fin D) : Finset V :=
  univ.filter fun t => P.record x i c = some t

def lastTwo (P : Color V D) (x : V) (c i j : Fin D) : Finset V :=
  lost P x c i ∪ hit (P.sweep x i c) x c j

theorem hit_one (P : Color V D) (x : V) (c i : Fin D) :
    (hit P x c i).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  exact Option.some.inj ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

theorem complementary (hi : i ∈ P.missing x) (hc : c ∉ P.missing x) :
    (hit P x c i).card + (lost P x c i).card ≤ 1 := by
  have l := lost_one hi hc
  by_cases h : P.record x i c = none
  · have em : hit P x c i = ∅ := by simp [hit,h]
    rw [residual,if_pos h] at l
    simpa only [em,card_empty,zero_add] using l
  rw [residual,if_neg h] at l
  have := hit_one P x c i
  omega

theorem combined (hi : i ∈ P.missing x) (hc : c ∉ P.missing x) (j : Fin D) :
    (hit P x c i).card + (lastTwo P x c i j).card ≤ 2 := by
  have u := card_union_le (lost P x c i) (hit (P.sweep x i c) x c j)
  have v := hit_one (P.sweep x i c) x c j
  have w := complementary hi hc
  unfold lastTwo
  omega

theorem off_hit (tx : t ≠ x) (hi : i ∈ P.missing x) (hc : c ∉ P.missing x)
    (m : P.miss t c) (ok : t ∉ hit P x c i) :
    (P.sweep x i c).miss t i := by
  have no : ¬ P.link i c x t := fun l =>
    ok (mem_filter.mpr ⟨mem_univ _,record_of (mem_missing.mp hi) (mt mem_missing.mpr hc) tx l m⟩)
  exact (off_path no).2.mpr m

/-- The common end of the third and fourth rows, including the edge
condition and both successive missing colors. -/
theorem last_success (tx : t ≠ x) (edge : P.edge w t c)
    (hi : i ∈ P.missing x) (hj : j ∈ P.missing x) (hc : c ∉ P.missing x)
    (ji : j ≠ i) (m : P.miss t i) (ok : t ∉ lastTwo P x c i j) :
    (P.sweep x i c).miss t c ∧
    ((P.sweep x i c).sweep x j c).edge w t i ∧
    ((P.sweep x i c).sweep x j c).miss t j := by
  have no : ¬ P.link i c x t := fun l =>
    ok (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,tx,l,m⟩))
  have mc := (off_path no).1.mpr m
  have e : (P.sweep x i c).edge w t i := by
    apply Color.symm
    rw [sweep_edge,if_pos no,Equiv.swap_apply_left]
    exact P.symm edge
  have same : (P.sweep x i c).missing x = P.missing x := by
    ext l; simp only [mem_missing,sweep_at_x]
  exact ⟨mc,(sweep_fixed ji.symm (show i ≠ c by rintro rfl; exact hc hi)).mpr e,
      off_hit tx (by rwa [same]) (by rwa [same]) mc (fun h => ok (mem_union_right _ h))⟩

theorem inside (hg : g ∈ P.missing x) (hd : d ∈ P.missing x) :
    bad P x g d d {g,d} = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨t,ht⟩
  obtain ⟨_,m,w,H,K,e,fg,fd,_,no⟩ := (mem_filter.mp ht).2
  have dg : d ≠ g := by rintro rfl; exact m ⟨_,P.symm e⟩
  exact no ⟨e,⟨m,fd,hd,fd,fun _ => rfl,by simpa [Row.convert,hd] using m⟩,dg,
    .inr (.inl ⟨fg,hg,rfl⟩)⟩

theorem inside_outside (hi : i ∈ P.missing x) (hc : c ∉ P.missing x) (ig : i ≠ g)
    (hg : g ∈ P.missing x) : bad P x g c i {g,i} ⊆ hit P x c i := by
  intro t ht
  obtain ⟨tx,m,w,H,K,e,fg,fc,dis,no⟩ := (mem_filter.mp ht).2
  by_contra ok
  have cv := off_hit tx hi hc m ok
  exact no ⟨e,⟨m,fc,hi,disjoint_left.mp dis (by simp),fun a => (hc a).elim,
    by simpa [Row.convert,hc] using cv⟩,ig,.inr (.inl ⟨fg,hg,rfl⟩)⟩

theorem outside_inside (hi : i ∈ P.missing x) (hj : j ∈ P.missing x)
    (hc : c ∉ P.missing x) (ji : j ≠ i) :
    bad P x c i i {i,j} ⊆ lastTwo P x c i j := by
  intro t ht
  obtain ⟨tx,m,w,H,K,e,fc,fi,dis,no⟩ := (mem_filter.mp ht).2
  by_contra ok
  have cv := last_success tx e hi hj hc ji m ok
  refine no ⟨e,⟨m,fi,hi,fi,fun _ => rfl,by simpa [Row.convert,hi] using m⟩,
    by rintro rfl; exact hc hi,.inr (.inr ⟨fc,hc,j,hj,disjoint_left.mp dis (by simp),ji,rfl,?_⟩)⟩
  simpa only [Row.convert,if_pos hi,finish] using cv

theorem both_outside (hi : i ∈ P.missing x) (hj : j ∈ P.missing x)
    (hg : g ∉ P.missing x) (hd : d ∉ P.missing x) (ji : j ≠ i) :
    bad P x g d i {i,j} ⊆ hit P x d i ∪ lastTwo (P.sweep x i d) x g i j := by
  intro t ht
  obtain ⟨tx,m,w,H,K,e,fg,fd,dis,no⟩ := (mem_filter.mp ht).2
  by_contra ok
  have gd : g ≠ d := by rintro rfl; exact m ⟨_,P.symm e⟩
  have gi : g ≠ i := by rintro rfl; exact hg hi
  have cv := off_hit tx hi hd m (fun h => ok (mem_union_left _ h))
  have same : (P.sweep x i d).missing x = P.missing x := by
    ext l; simp only [mem_missing,sweep_at_x]
  have ee : (P.sweep x i d).edge w t g := (sweep_fixed gi gd).mpr e
  have u := last_success tx ee (i:=i) (by rwa [same]) (j:=j) (by rwa [same])
    (by rwa [same]) ji cv (fun h => ok (mem_union_right _ h))
  refine no ⟨e,⟨m,fd,hi,disjoint_left.mp dis (by simp),fun a => (hd a).elim,
    by simpa [Row.convert,hd] using cv⟩,gi.symm,
    .inr (.inr ⟨fg,hg,j,hj,disjoint_left.mp dis (by simp),ji,rfl,?_⟩)⟩
  simpa only [Row.convert,if_neg hd,finish] using u

end
end V6.DCount.Direct
