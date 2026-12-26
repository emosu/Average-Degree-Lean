import V6.SpecialBase

/-! Recovery of the special edge from its color, missing label,
and recorded terminal. Count each test once even if there are several openings. -/
namespace V6.Row.Retain
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P B : Color V D} {x y z w t : V}
  {F I O C H K : Finset (Fin D)} {a e g d : Fin D} {n : ℕ}

def specials (P : Color V D) (x y z : V) (a e : Fin D) (F : Finset (Fin D)) :
    Finset (V × V × Fin D) :=
  univ.filter fun r => r.2.1 ≠ x ∧ P.miss r.2.1 r.2.2 ∧
    ∃ g ∈ ({a,e} : Finset (Fin D)), P.edge r.1 r.2.1 g ∧
      ∃ B I O, Admit P B x y z r.1 a e F I O ∧ r.2.2 ∉ shield F I O a e ∧
        ¬ Flexible P x r.1 r.2.1 (shield F I O a e) (insert e (insert a I)) g r.2.2 4

theorem mem_specials (tx : t ≠ x) (wt : P.edge w t g) (sp : g = a ∨ g = e)
    (ad : Admit P B x y z w a e F I O)
    (md : P.miss t d) (fd : d ∉ shield F I O a e)
    (bad : ¬ Flexible P x w t (shield F I O a e) (insert e (insert a I)) g d 4) :
    (w,t,d) ∈ specials P x y z a e F :=
  mem_filter.mpr ⟨mem_univ _,tx,md,g,by simpa using sp,wt,B,I,O,ad,fd,bad⟩

private def charges (P : Color V D) (x : V) (a e : Fin D) (r : V × V × Fin D) :=
  (({a,e} : Finset (Fin D)) ×ˢ (P.missing x ×ˢ P.outside x e)).filter fun j =>
    P.edge r.1 r.2.1 j.1 ∧ P.record x j.2.1 j.2.2 = some r.2.1 ∧ j.2.2 = r.2.2

omit [Fintype V] in
private theorem recover {r s : V × V × Fin D} {j : Fin D × Fin D × Fin D}
    (h : j ∈ charges P x a e r) (k : j ∈ charges P x a e s) : r = s := by
  rcases r with ⟨w,t,d⟩
  rcases s with ⟨u,v,c⟩
  obtain ⟨ew,rw,dw⟩ := (mem_filter.mp h).2
  obtain ⟨eu,ru,du⟩ := (mem_filter.mp k).2
  have tv : t = v := Option.some.inj (rw.symm.trans ru)
  have dc : d = c := dw.symm.trans du
  cases tv
  cases dc
  cases P.det (P.symm ew) (P.symm eu)
  rfl

private theorem charges_many (hn : n ≤ (P.missing x \ insert e (insert a F)).card)
    {r : V × V × Fin D} (hr : r ∈ specials P x y z a e F) :
    n - 6 ≤ (charges P x a e r).card := by
  rcases r with ⟨w,t,d⟩
  obtain ⟨tx,md,g,sp,wt,B,I,O,ad,fd,bad⟩ := (mem_filter.mp hr).2
  obtain ⟨out,b⟩ := special_records ad.stage hn tx wt sp md fd bad
  apply b.trans
  apply card_le_card_of_injOn (fun i => (g,i,d))
  · intro i hi
    obtain ⟨ix,rec⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sp,mem_product.mpr ⟨ix,out⟩⟩,wt,rec,rfl⟩
  · intro i _ i' _ heq
    exact congrArg (fun j : Fin D × Fin D × Fin D => j.2.1) heq

theorem specials_bound (y z : V) (hn : n ≤ (P.missing x \ insert e (insert a F)).card) :
    (n-6) * (specials P x y z a e F).card ≤
      2 * (P.missing x).card * (P.outside x e).card := by
  let S := specials P x y z a e F
  have dj : Set.PairwiseDisjoint (↑S : Set (V × V × Fin D)) (charges P x a e) := by
    intro r _ s _ ne
    exact disjoint_left.mpr fun _ hr hs => ne (recover hr hs)
  have b := sum_le_sum (s := S) fun r hr => charges_many hn (r := r) (y := y) (z := z) hr
  rw [sum_const,smul_eq_mul,mul_comm,← card_biUnion dj] at b
  have sub : S.biUnion (charges P x a e) ⊆
      ({a,e} : Finset (Fin D)) ×ˢ (P.missing x ×ˢ P.outside x e) := by
    intro j hj
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp hr).1
  refine (b.trans (card_le_card sub)).trans ?_
  rw [card_product,card_product,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_le_two)

end
end V6.Row.Retain
