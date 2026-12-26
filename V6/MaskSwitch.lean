import V6.MaskBase

namespace V6.Color
open scoped Classical
noncomputable section
namespace Mask
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y v u t w r s : V}
  {a i j e b c d f : Fin D}

theorem last (p : Points x y v u t) (k : Palette a i j e) (h : Deny P x y v u t)
    (xa : P.miss x a) (xi : P.miss x i) (xj : P.miss x j)
    (ya : P.miss y a) (ye : P.miss y e)
    (vi : P.miss v i) (vj : P.miss v j)
    (ua : P.miss u a) (ui : P.miss u i)
    (ti : P.miss t i) (te : P.miss t e) : False := by
  by_cases hv : P.link i e x v
  · have hu := exclude k.ie (link_symm hv) p.xv.symm p.vu p.xu (.inl vi) (.inl xi) (.inl ui)
    have uy : ¬ P.link i e u v := fun l => hu (link_symm l)
    have ux : ¬ P.link i e u x := fun l => (exclude k.ie hv p.xv p.xu p.vu (.inl xi) (.inl vi) (.inl ui)) (link_symm l)
    by_cases hy : P.link i e u y
    · exact Deny.now (h.trans (Q := P.change i e u) (fun _ _ => change_adj)) j i a i k.ij.symm k.ai.symm k.ij.symm
        (unchanged xj k.ij.symm k.je) (unchanged vj k.ij.symm k.je) (away xi ux) (left ye hy) (unchanged ya k.ai k.ae) (unchanged ua k.ai k.ae) (away vi uy) (both ti te).1
    · exact Deny.now (h.trans (Q := P.change i e u) (fun _ _ => change_adj)) j a e i k.aj.symm k.ae k.ij.symm
        (unchanged xj k.ij.symm k.je) (unchanged vj k.ij.symm k.je) (unchanged xa k.ai k.ae) (unchanged ya k.ai k.ae) (away ye hy) (right ui (.refl)) (away vi uy) (both ti te).1
  · by_cases hy : P.link i e x y
    · have hu := exclude k.ie hy p.xy p.xu p.yu (.inl xi) (.inr ye) (.inl ui)
      exact Deny.now (h.trans (Q := P.change i e x) (fun _ _ => change_adj)) j a i i k.aj.symm k.ai k.ij.symm
        (unchanged xj k.ij.symm k.je) (unchanged vj k.ij.symm k.je) (unchanged xa k.ai k.ae) (unchanged ya k.ai k.ae) (left ye hy) (away ui hu) (away vi hv) (both ti te).1
    · exact Deny.now (h.trans (Q := P.change i e x) (fun _ _ => change_adj)) j e a i k.je k.ae.symm k.ij.symm
        (unchanged xj k.ij.symm k.je) (unchanged vj k.ij.symm k.je) (right xi (.refl)) (away ye hy) (unchanged ya k.ai k.ae) (unchanged ua k.ai k.ae) (away vi hv) (both ti te).1

theorem splitPair (p : Points x y v u t) (k : Palette a i j e) (h : Deny P x y v u t)
    (xa : P.miss x a) (xi : P.miss x i) (xj : P.miss x j)
    (ya : P.miss y a) (ye : P.miss y e)
    (vi : P.miss v i) (ve : P.miss v e)
    (ua : P.miss u a) (ui : P.miss u i)
    (ti : P.miss t i) (tj : P.miss t j) : False := by
  by_cases hxv : P.link j e x v
  · have h1 := exclude k.je hxv p.xv p.xy p.yv.symm (.inl xj) (.inr ve) (.inr ye)
    have h2 := exclude k.je hxv p.xv p.xt p.vt (.inl xj) (.inr ve) (.inl tj)
    exact Deny.now (h.trans (Q := P.change j e x) (fun _ _ => change_adj)) i e a j k.ie k.ae.symm k.ij
      (unchanged xi k.ij k.ie) (unchanged vi k.ij k.ie) (right xj (.refl)) (away ye h1) (unchanged ya k.aj k.ae) (unchanged ua k.aj k.ae) (left ve hxv) (away tj h2)
  by_cases hxt : P.link j e x t
  · have h1 := exclude k.je hxt p.xt p.xy p.yt.symm (.inl xj) (.inl tj) (.inr ye)
    have h2 := exclude k.je hxt p.xt p.xv p.vt.symm (.inl xj) (.inl tj) (.inr ve)
    exact Deny.now (h.trans (Q := P.change j e x) (fun _ _ => change_adj)) i e a e k.ie k.ae.symm k.ie
      (unchanged xi k.ij k.ie) (unchanged vi k.ij k.ie) (right xj (.refl)) (away ye h1) (unchanged ya k.aj k.ae) (unchanged ua k.aj k.ae) (away ve h2) (right tj hxt)
  by_cases hyv : P.link j e y v
  · have h1 := exclude k.je hyv p.yv p.xy.symm p.xv.symm (.inr ye) (.inr ve) (.inl xj)
    have h2 := exclude k.je hyv p.yv p.yt p.vt (.inr ye) (.inr ve) (.inl tj)
    exact Deny.now (h.trans (Q := P.change j e y) (fun _ _ => change_adj)) i j a j k.ij k.aj.symm k.ij
      (unchanged xi k.ij k.ie) (unchanged vi k.ij k.ie) (away xj h1) (left ye (.refl)) (unchanged ya k.aj k.ae) (unchanged ua k.aj k.ae) (left ve hyv) (away tj h2)
  by_cases hyt : P.link j e y t
  · have h1 := exclude k.je hyt p.yt p.xy.symm p.xt.symm (.inr ye) (.inl tj) (.inl xj)
    have h2 := exclude k.je hyt p.yt p.yv p.vt.symm (.inr ye) (.inl tj) (.inr ve)
    exact Deny.now (h.trans (Q := P.change j e y) (fun _ _ => change_adj)) i j a e k.ij k.aj.symm k.ie
      (unchanged xi k.ij k.ie) (unchanged vi k.ij k.ie) (away xj h1) (left ye (.refl)) (unchanged ya k.aj k.ae) (unchanged ua k.aj k.ae) (away ve h2) (right tj hyt)
  let S := fun w => P.link j e v w ∨ P.link j e t w
  have closed : ∀ {r s}, P.pair j e r s → (S r ↔ S s) :=
    fun l => or_congr (sameSide l) (sameSide l)
  have ox : ¬ S x := fun a => a.elim (fun l => hxv (link_symm l)) (fun l => hxt (link_symm l))
  have oy : ¬ S y := fun a => a.elim (fun l => hyv (link_symm l)) (fun l => hyt (link_symm l))
  have ov : S v := .inl .refl
  have ot : S t := .inr .refl
  have hn : Deny (P.repaint j e S closed) x y v u t := h.trans (fun _ _ => repaint_adj)
  apply last p k hn
  all_goals rw [repaint_miss]
  all_goals simp only [if_neg ox, if_neg oy, if_pos ov, if_pos ot, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne k.ij k.ie,
    Equiv.swap_apply_of_ne_of_ne k.aj k.ae, ite_self] <;> assumption

theorem shared (p : Points x y v u t) (k : Palette a i j e) (h : Deny P x y v u t)
    (xa : P.miss x a) (xi : P.miss x i) (xj : P.miss x j)
    (ya : P.miss y a) (ye : P.miss y e)
    (vi : P.miss v i) (ve : P.miss v e)
    (ui : P.miss u i) (ue : P.miss u e)
    (ti : P.miss t i) (tj : P.miss t j) : False := by
  by_cases hx : ¬ P.link j e x y ∧ ¬ P.link j e x u
  · by_cases lm : P.link j e x v
    · have ln := exclude k.je lm p.xv p.xt p.vt (.inl xj) (.inr ve) (.inl tj)
      exact Deny.now (h.trans (Q := P.change j e x) (fun _ _ => change_adj)) i a e j k.ai.symm k.ae k.ij
        (unchanged xi k.ij k.ie) (unchanged vi k.ij k.ie) (unchanged xa k.aj k.ae) (unchanged ya k.aj k.ae) (away ye hx.1) (away ue hx.2) (left ve lm) (away tj ln)
    · exact Deny.now (h.trans (Q := P.change j e x) (fun _ _ => change_adj)) e a e i k.ae.symm k.ae k.ie.symm
        (right xj (.refl)) (away ve lm) (unchanged xa k.aj k.ae) (unchanged ya k.aj k.ae) (away ye hx.1) (away ue hx.2) (unchanged vi k.ij k.ie) (unchanged ti k.ij k.ie)
  have xo : P.link j e y x ∨ P.link j e u x := by
    by_cases l : P.link j e x y
    · exact .inl (link_symm l)
    exact .inr (link_symm (by by_contra n; exact hx ⟨l,n⟩))
  by_cases hv : ¬ P.link j e v y ∧ ¬ P.link j e v u
  · by_cases lm : P.link j e v x
    · have ln := exclude k.je lm p.xv.symm p.vt p.xt (.inr ve) (.inl xj) (.inl tj)
      exact Deny.now (h.trans (Q := P.change j e v) (fun _ _ => change_adj)) i a e j k.ai.symm k.ae k.ij
        (unchanged xi k.ij k.ie) (unchanged vi k.ij k.ie) (unchanged xa k.aj k.ae) (unchanged ya k.aj k.ae) (away ye hv.1) (away ue hv.2) (left ve (.refl)) (away tj ln)
    · exact Deny.now (h.trans (Q := P.change j e v) (fun _ _ => change_adj)) j a e i k.aj.symm k.ae k.ij.symm
        (away xj lm) (left ve (.refl)) (unchanged xa k.aj k.ae) (unchanged ya k.aj k.ae) (away ye hv.1) (away ue hv.2) (unchanged vi k.ij k.ie) (unchanged ti k.ij k.ie)
  have vo : P.link j e y v ∨ P.link j e u v := by
    by_cases l : P.link j e v y
    · exact .inl (link_symm l)
    exact .inr (link_symm (by by_contra n; exact hv ⟨l,n⟩))
  by_cases ht : ¬ P.link j e t y ∧ ¬ P.link j e t u
  · by_cases lm : P.link j e t v
    · have ln := exclude k.je lm p.vt.symm p.xt.symm p.xv.symm (.inl tj) (.inr ve) (.inl xj)
      exact Deny.now (h.trans (Q := P.change j e t) (fun _ _ => change_adj)) j a e i k.aj.symm k.ae k.ij.symm
        (away xj ln) (left ve lm) (unchanged xa k.aj k.ae) (unchanged ya k.aj k.ae) (away ye ht.1) (away ue ht.2) (unchanged vi k.ij k.ie) (unchanged ti k.ij k.ie)
    · exact Deny.now (h.trans (Q := P.change j e t) (fun _ _ => change_adj)) i a e e k.ai.symm k.ae k.ie
        (unchanged xi k.ij k.ie) (unchanged vi k.ij k.ie) (unchanged xa k.aj k.ae) (unchanged ya k.aj k.ae) (away ye ht.1) (away ue ht.2) (away ve lm) (right tj (.refl))
  have to' : P.link j e y t ∨ P.link j e u t := by
    by_cases l : P.link j e t y
    · exact .inl (link_symm l)
    exact .inr (link_symm (by by_contra n; exact ht ⟨l,n⟩))
  rcases xo with l|l
  · have lv := exclude k.je l p.xy.symm p.yv p.xv (.inr ye) (.inl xj) (.inr ve)
    have lt := exclude k.je l p.xy.symm p.yt p.xt (.inr ye) (.inl xj) (.inl tj)
    exact (exclude k.je (vo.resolve_left lv) p.vu.symm p.ut p.vt (.inr ue) (.inr ve) (.inl tj)) (to'.resolve_left lt)
  · have lv := exclude k.je l p.xu.symm p.vu.symm p.xv (.inr ue) (.inl xj) (.inr ve)
    have lt := exclude k.je l p.xu.symm p.ut p.xt (.inr ue) (.inl xj) (.inl tj)
    exact (exclude k.je (vo.resolve_right lv) p.yv p.yt p.vt (.inr ye) (.inr ve) (.inl tj)) (to'.resolve_right lt)

theorem singletonStep (p : Points x y v u t) (k : Palette a i j e) (h : Deny P x y v u t)
    (xa : P.miss x a) (xi : P.miss x i) (xj : P.miss x j)
    (ya : P.miss y a) (ye : P.miss y e)
    (va : P.miss v a) (vi : P.miss v i)
    (ui : P.miss u i) (ue : P.miss u e)
    (ti : P.miss t i) (tj : P.miss t j) : False := by
  by_cases hv : P.link a j y v
  · have ht : ¬ P.link a j t y := fun l => (exclude k.aj hv p.yv p.yt p.vt (.inl ya) (.inl va) (.inr tj)) (link_symm l)
    have ht' : ¬ P.link a j t v := fun l => (exclude k.aj (link_symm hv) p.yv.symm p.vt p.yt (.inl va) (.inl ya) (.inr tj)) (link_symm l)
    exact Deny.now (h.trans (Q := P.change a j t) (fun _ _ => change_adj)) i a e a k.ai.symm k.ae k.ai.symm
      (unchanged xi k.ai.symm k.ij) (unchanged vi k.ai.symm k.ij) (both xa xj).1 (away ya ht) (unchanged ye k.ae.symm k.je.symm) (unchanged ue k.ae.symm k.je.symm) (away va ht') (left tj (.refl))
  by_cases ht : P.link a j y t
  · have hy : ¬ P.link a j v y := fun l => hv (link_symm l)
    exact Deny.now (h.trans (Q := P.change a j v) (fun _ _ => change_adj)) j a e i k.aj.symm k.ae k.ij.symm
      (both xa xj).2 (right va (.refl)) (both xa xj).1 (away ya hy) (unchanged ye k.ae.symm k.je.symm) (unchanged ue k.ae.symm k.je.symm) (unchanged vi k.ai.symm k.ij) (unchanged ti k.ai.symm k.ij)
  exact Deny.now (h.trans (Q := P.change a j y) (fun _ _ => change_adj)) a j e i k.aj k.je k.ai
    (both xa xj).1 (away va hv) (both xa xj).2 (right ya (.refl)) (unchanged ye k.ae.symm k.je.symm) (unchanged ue k.ae.symm k.je.symm) (unchanged vi k.ai.symm k.ij) (unchanged ti k.ai.symm k.ij)

theorem impossible (p : Points x y v u t) (k : Palette a i j e) (h : Deny P x y v u t)
    (xa : P.miss x a) (xi : P.miss x i) (xj : P.miss x j)
    (ya : P.miss y a) (ye : P.miss y e)
    (va : P.miss v a) (vi : P.miss v i)
    (ua : P.miss u a) (ui : P.miss u i)
    (ti : P.miss t i) (tj : P.miss t j) : False := by
  by_cases hv : P.link a e v x
  · have hu : ¬ P.link a e u v := fun l => (exclude k.ae hv p.xv.symm p.vu p.xu (.inl va) (.inl xa) (.inl ua)) (link_symm l)
    have hx : ¬ P.link a e u x := fun l => (exclude k.ae (link_symm hv) p.xv p.xu p.vu (.inl xa) (.inl va) (.inl ua)) (link_symm l)
    exact singletonStep p k (h.trans (Q := P.change a e u) (fun _ _ => change_adj))
      (away xa hx) (unchanged xi k.ai.symm k.ie) (unchanged xj k.aj.symm k.je) (both ya ye).1 (both ya ye).2 (away va hu) (unchanged vi k.ai.symm k.ie) (unchanged ui k.ai.symm k.ie) (right ua (.refl)) (unchanged ti k.ai.symm k.ie) (unchanged tj k.aj.symm k.je)
  by_cases hu : P.link a e v u
  · exact shared p k (h.trans (Q := P.change a e v) (fun _ _ => change_adj))
      (away xa hv) (unchanged xi k.ai.symm k.ie) (unchanged xj k.aj.symm k.je) (both ya ye).1 (both ya ye).2 (unchanged vi k.ai.symm k.ie) (right va (.refl)) (unchanged ui k.ai.symm k.ie) (right ua hu) (unchanged ti k.ai.symm k.ie) (unchanged tj k.aj.symm k.je)
  exact splitPair p k (h.trans (Q := P.change a e v) (fun _ _ => change_adj))
    (away xa hv) (unchanged xi k.ai.symm k.ie) (unchanged xj k.aj.symm k.je) (both ya ye).1 (both ya ye).2 (unchanged vi k.ai.symm k.ie) (right va (.refl)) (away ua hu) (unchanged ui k.ai.symm k.ie) (unchanged ti k.ai.symm k.ie) (unchanged tj k.aj.symm k.je)

end Mask
end
end V6.Color
