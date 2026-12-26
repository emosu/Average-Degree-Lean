import V6.L01First

/-! The remaining triples admit two interchanges. The last color on
the image records the free label, so both changes can be undone. -/
namespace V6.LCount
open Color Graph Graph.Chain Loss Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {Q : Space P x y} {a e b i : Fin D}

private def second (e : Fin D) (t : V) (u : Offered P x y) : Obs P x y :=
  (flipAt u.2 e t (flipAt u.1.2.a e t u.1.1),{u.1.2 with c := u.2})

private def inverse (e : Fin D) (t : V) (v : Obs P x y) : Offered P x y :=
  ⟨(flipAt v.2.a e t (flipAt v.2.c e t v.1),{v.2 with c := v.2.a}),v.2.c⟩

private theorem reverse_second (u : Offered P x y) (hu : u ∈ etaChoices (missing01 P x y e t) t) :
    inverse e t (second e t u) = u := by
  rcases u with ⟨⟨Q,⟨z,w,a,b,c⟩⟩,i⟩
  have ca : c = a := (mem_filter.mp (mem_filter.mp (mem_sigma.mp hu).1).1).2
  subst c
  simp only [second,inverse,flip_inv i e t (flipAt a e t Q),flip_inv a e t Q]

private theorem second_image (h : AtT G P x y e t) (u : Offered P x y)
    (hu : u ∈ etaChoices (missing01 P x y e t) t) :
    second e t u ∈ Jset P x y e t := by
  rcases u with ⟨⟨Q,r⟩,i⟩
  simp only [etaChoices,mem_sigma,missing01,eq01,mem_filter,N01,mem_rows,common,mem_inter] at hu
  obtain ⟨⟨⟨⟨l,hb,_⟩,ca⟩,mte⟩,ix,it⟩ := hu
  have mt := mem_missing.mp it
  have ae : Q.val.edge r.w t r.a := ca ▸ l.wt
  have ia : i ≠ r.a := by intro he; exact mt ⟨r.w,Q.val.symm (he.symm ▸ ae)⟩
  let R := flipAt r.a e t Q
  let S := flipAt i e t R
  obtain ⟨y1,_,w1,_,_,k1⟩ := flip_eta (h.sample Q).B h.xt.symm h.ty
    ((Q.property.2.1 _).mpr (mem_missing.mp l.inside)) ((Q.property.2.2 _).mpr h.my) (.inr mte)
  have it' : R.val.miss t i := by
    rintro ⟨v,g⟩
    exact mt ⟨v,(k1 t v i ia (h.not_e ix)).mp g⟩
  obtain ⟨y2,w2,_,_,_,k2⟩ := flip_eta (h.sample R).B h.xt.symm h.ty
    ((R.property.2.1 _).mpr (mem_missing.mp ix)) ((R.property.2.2 _).mpr h.my) (.inl it')
  have na := outside_ne hb l.inside
  have ni := outside_ne hb ix
  have line : Line S t {r with c := i} :=
    ⟨l.inside,(y2 _ _).mpr ((y1 _ _).mpr l.yz),
      (k2 _ _ _ ni.1 ni.2).mpr ((k1 _ _ _ na.1 na.2).mpr l.zw),
      (w2 _).mpr ((w1 _).mpr ae)⟩
  exact mem_filter.mpr ⟨mem_rows.mpr ⟨line,hb,mem_insert_of_mem ix⟩,ia⟩

theorem missing_le_J (h : AtT G P x y e t) :
    (D - G.deg x - G.deg t) * (missing01 P x y e t).card ≤ (Jset P x y e t).card := by
  refine (k_choices h _).trans (card_le_card_of_injOn (second e t) (second_image h) ?_)
  intro u hu v hv eq
  exact (reverse_second u hu).symm.trans ((congrArg (inverse e t) eq).trans (reverse_second v hv))

theorem low01 (h : AtT G P x y e t) :
    let k := D - G.deg x - G.deg t
    k * (N01 P x y e t).card ≤ (k+2) * (Jset P x y e t).card := by
  intro k
  have m : (missing01 P x y e t).card + (seeing01 P x y e t).card = (eq01 P x y e t).card :=
    filter_card_add_filter_neg_card_eq_card (fun v : Obs P x y => v.1.val.miss t e)
  have n : (eq01 P x y e t).card + (Jset P x y e t).card = (N01 P x y e t).card :=
    filter_card_add_filter_neg_card_eq_card (fun v : Obs P x y => v.2.c = v.2.a)
  have first := Nat.mul_le_mul_left k (seeing_le_missing h)
  have last : k * (missing01 P x y e t).card ≤ (Jset P x y e t).card := missing_le_J h
  rw [← n, ← m, Nat.mul_add,Nat.mul_add,Nat.add_mul]
  omega

end
end V6.LCount
