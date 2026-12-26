import V6.ArmsPair
import Mathlib.Data.Finset.Prod

/-! Choosing two of four arms and preparing their terminal colors. -/
namespace V6.Arms
open Color Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : ℕ} {P : Color V D} {K J : Finset (Fin D)}
  {x y z u v : V} {a e r s q : Fin D} {w t : Fin 4 → V} {b c : Fin 4 → Fin D}

structure Four (K : Finset (Fin D)) (P : Color V D) (x y z : V)
    (e a : Fin D) (w t : Fin 4 → V) (b c : Fin 4 → Fin D) (J : Finset (Fin D)) : Prop where
  sites : ∀ i j, i ≠ j → Sites x y z (w i) (w j) (t i) (t j)
  colors : ∀ i j, i ≠ j → Palette K a (b i) (b j) (c i) (c j)
  blank : ¬P.adj x y
  ke : e ∈ K
  only : ∀ i ∈ K, i ≠ e → P.miss x i
  my : P.miss y e
  ea : P.edge y z a
  eb : ∀ i, P.edge z (w i) (b i)
  ec : ∀ i, P.edge (w i) (t i) (c i)
  size : 6 ≤ J.card
  sub : J ⊆ K
  misses : ∀ i, ∀ r ∈ J, P.miss (t i) r
  na : a ∉ J
  ne : e ∉ J
  nb : ∀ i, b i ∉ J
  nc : ∀ i, c i ∉ J

private theorem selectPair (A B : Fin 4 → Fin 4 → Prop)
    (ha : ∀ i j k, i ≠ j → i ≠ k → A i j → A i k → j = k)
    (hb : ∀ i j k, i ≠ j → i ≠ k → B i j → B i k → j = k) :
    ∃ i j, i ≠ j ∧ ¬ A i j ∧ ¬ B j i := by
  have lift (F : Fin 4 → Fin 4 → Prop)
      (hf : ∀ i j k, i ≠ j → i ≠ k → F i j → F i k → j = k) :
      ∃ f : Fin 4 → Fin 4, ∀ i j, i ≠ j → F i j → j = f i := by
    let f := fun i => if g : ∃ j, i ≠ j ∧ F i j then g.choose else i
    refine ⟨f,?_⟩
    intro i j ne h
    have g : ∃ j, i ≠ j ∧ F i j := ⟨j,ne,h⟩
    rw [show f i = g.choose by simp [f,g]]
    exact hf _ _ _ ne g.choose_spec.1 h g.choose_spec.2
  obtain ⟨f,hf⟩ := lift A ha
  obtain ⟨g,hg⟩ := lift B hb
  let S : Finset (Fin 4) := univ
  let U := S.image (fun i => (i,i))
  let W := S.image (fun i => (i,f i))
  let X := S.image (fun i => (g i,i))
  by_contra h
  have sub : S ×ˢ S ⊆ U ∪ W ∪ X := by
    rintro ⟨i,j⟩ _
    by_cases n : i = j
    · subst j
      exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image.mpr ⟨i,mem_univ _,rfl⟩))))
    by_cases hij : A i j
    · have eq := hf i j n hij
      exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_image.mpr ⟨i,mem_univ _,Prod.ext rfl eq.symm⟩))))
    have hji : B j i := by
      by_contra hn
      exact h ⟨i,j,n,hij,hn⟩
    exact mem_union.mpr (.inr (mem_image.mpr ⟨j,mem_univ _,Prod.ext (hg j i (Ne.symm n) hji).symm rfl⟩))
  have a1 : U.card ≤ S.card := card_image_le
  have a2 : W.card ≤ S.card := card_image_le
  have a3 : X.card ≤ S.card := card_image_le
  have a4 := card_union_le U W
  have a5 := (card_le_card sub).trans (card_union_le _ _)
  have ns : S.card = 4 := by simp [S]
  rw [card_product,ns] at a5
  omega

theorem untouched {r s q : Fin D} (rq : q ≠ r) (sq : q ≠ s) :
    (P.change r s x).edge u v q ↔ P.edge u v q := by
  rw [change_edge, Equiv.swap_apply_of_ne_of_ne rq sq, ite_self]

theorem sameLink {p : Fin D} (qr : q ≠ r) (qs : q ≠ s)
    (pr : p ≠ r) (ps : p ≠ s) :
    (P.change r s x).link q p u v ↔ P.link q p u v := by
  have H : (P.change r s x).pair q p = P.pair q p := by
    funext i j
    exact propext (or_congr (untouched qr qs) (untouched pr ps))
  unfold link
  rw [H]

variable [Fintype V]

theorem keepEnds (H : ¬Row.Completes K P x y)
    (bl : ¬P.adj x y) (ke : e ∈ K) (hx : ∀ i ∈ K, i ≠ e → P.miss x i)
    (hy : P.miss y e) (xy : x ≠ y) (xu : x ≠ u) (yu : y ≠ u)
    (kr : r ∈ K) (ks : s ∈ K) (se : s ≠ e) (mu : P.miss u s) :
    (∀ i ∈ K, i ≠ e → (P.change r s u).miss x i) ∧ (P.change r s u).miss y e := by
  by_cases re : r = e
  · subst r
    have l := Row.step_link xy bl H ke ks (hx s ks se) hy
    have n := Mask.exclude se.symm l xy xu yu (.inr (hx s ks se)) (.inl hy) (.inr mu)
    have nu : ¬ P.link e s u x := fun g => n (link_symm g)
    have nv : ¬ P.link e s u y := fun g => n (l.trans (link_symm g))
    exact ⟨fun i ki ne => Mask.away (hx i ki ne) nu, Mask.away hy nv⟩
  refine ⟨?_,Mask.unchanged hy (Ne.symm re) se.symm⟩
  intro i ki ne
  by_cases ir : i = r
  · subst i
    exact (Mask.both (hx r kr re) (hx s ks se)).1
  by_cases is : i = s
  · subst i
    exact (Mask.both (hx r kr re) (hx s ks se)).2
  exact Mask.unchanged (hx i ki ne) ir is




omit [Fintype V] in
/-- Every terminal is distinct under a presumed obstruction. This is the
first application of the two-arm rule. -/
private theorem terminals (pair : PairRule V D)
    (H : Four K P x y z e a w t b c J) (hn : ¬ Row.Completes K P x y) :
    Function.Injective t := by
  intro i j eq
  by_contra h
  exact hn (pair (H.sites i j h) (H.colors i j h) H.blank H.ke H.only H.my H.ea
    (H.eb i) (H.eb j) (H.ec i) (H.ec j) (.inl eq) J (le_trans (by decide) H.size)
    H.sub (fun _ hq => ⟨H.misses i _ hq,H.misses j _ hq⟩) H.na
    (H.nb i) (H.nb j) (H.nc i) (H.nc j))

private theorem prepare (pair : PairRule V D)
    (H : Four K P x y z e a w t b c J) (hn : ¬ Row.Completes K P x y)
    (hr : r ∈ J) (hs : s ∈ J) (rs : r ≠ s)
    {i j : Fin 4} (ij : i ≠ j)
    (n1 : ¬P.link (c i) r (t i) (t j))
    (n2 : ¬P.link (c j) s (t j) (t i)) : False := by
  have S := H.sites i j ij
  have A := H.colors i j ij
  have nr {q} (h : q ∉ J) : q ≠ r := fun e' => h (e'.symm ▸ hr)
  have ns {q} (h : q ∉ J) : q ≠ s := fun e' => h (e'.symm ▸ hs)
  have kr := H.sub hr
  have ks := H.sub hs
  let Q := P.change (c i) r (t j)
  let R := Q.change (c j) s (t i)
  have G1 : Row.Keeps K P Q := Row.keeps_change A.kc kr P _
  have G2 : Row.Keeps K Q R := Row.keeps_change A.kf ks Q _
  have adj1 (u v) : Q.adj u v ↔ P.adj u v := change_adj
  have adj2 (u v) : R.adj u v ↔ Q.adj u v := change_adj
  have nQ : ¬Row.Completes K Q x y := G1.transport adj1 hn
  have nR : ¬Row.Completes K R x y := G2.transport adj2 nQ
  have blQ : ¬Q.adj x y := fun h => H.blank ((adj1 _ _).mp h)
  have blR : ¬R.adj x y := fun h => blQ ((adj2 _ _).mp h)
  have uQ := keepEnds hn H.blank H.ke H.only H.my S.xy S.xu S.yu
    A.kc kr (nr H.ne).symm (H.misses j _ hr)
  have uR := keepEnds nQ blQ H.ke uQ.1 uQ.2 S.xy S.xt S.yt A.kf ks (ns H.ne).symm
    (show Q.miss (t i) s from Mask.unchanged (H.misses i _ hs) (ns (H.nc i)).symm rs.symm)
  have fi {u v q} (h : P.edge u v q) (h' : q ∉ J) (hc : q ≠ c i) (hf : q ≠ c j) :
      R.edge u v q := (untouched hf (ns h')).mpr ((untouched hc (nr h')).mpr h)
  have ei : R.edge (w i) (t i) (c i) := by
    apply (untouched A.cf (ns (H.nc i))).mpr
    apply Q.symm
    unfold Q
    rw [change_edge, if_neg (show ¬P.link (c i) r (t j) (t i) from fun h => n1 (link_symm h))]
    exact P.symm (H.ec i)
  have ej : R.edge (w j) (t j) (c j) := by
    have n : ¬ Q.link (c j) s (t i) (t j) := fun h => n2 (link_symm
      ((sameLink A.cf.symm (nr (H.nc j)) (ns (H.nc i)).symm rs.symm).mp h))
    apply R.symm
    unfold R
    rw [change_edge, if_neg n]
    exact Q.symm ((untouched A.cf.symm (nr (H.nc j))).mpr (H.ec j))
  have mf : R.miss (t i) (c j) :=
    Mask.left (Mask.unchanged (H.misses i _ hs) (ns (H.nc i)).symm rs.symm) .refl
  have mc : R.miss (t j) (c i) :=
    Mask.unchanged (Mask.left (H.misses j _ hr) .refl) A.cf (ns (H.nc i))
  let T := (J.erase r).erase s
  have sub : T ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
  have sz : 4 ≤ T.card := by
    unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨rs.symm,hs⟩), card_erase_of_mem hr]
    have := H.size
    omega
  have mm {q} (hq : q ∈ T) (k) : R.miss (t k) q := by
    have h := sub hq
    have neq {u} (hu : u ∉ J) : q ≠ u := fun e' => hu (e' ▸ h)
    exact Mask.unchanged (Mask.unchanged (H.misses k _ h) (neq (H.nc i))
      (mem_erase.mp (mem_erase.mp hq).2).1) (neq (H.nc j)) (mem_erase.mp hq).1
  exact nR (pair S A blR H.ke uR.1 uR.2 (fi H.ea H.na A.ac A.af)
    (fi (H.eb i) (H.nb i) A.bc A.bf) (fi (H.eb j) (H.nb j) A.dc A.df)
    ei ej (.inr ⟨mf,mc⟩) T sz (sub.trans H.sub) (fun _ hq => ⟨mm hq i,mm hq j⟩)
    (fun h => H.na (sub h)) (fun h => H.nb i (sub h)) (fun h => H.nb j (sub h))
    (fun h => H.nc i (sub h)) (fun h => H.nc j (sub h)))

theorem fourArms (pair : PairRule V D) (H : Four K P x y z e a w t b c J) :
    Row.Completes K P x y := by
  by_contra hn
  have inj := terminals pair H hn
  obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp ((by decide : 1 < 6).trans_le H.size)
  let bad (q : Fin D) (i j : Fin 4) := P.link (c i) q (t i) (t j)
  have unique {q} (hq : q ∈ J) :
      ∀ i j k, i ≠ j → i ≠ k → bad q i j → bad q i k → j = k := by
    intro i j k ij ik hij hik
    have neq : c i ≠ q := fun eq => H.nc i (eq.symm ▸ hq)
    have h := third neq (inj.ne ij) (.inr (H.misses i _ hq))
      (.inr (H.misses j _ hq)) (.inr (H.misses k _ hq)) hij hik
    exact (inj (h.resolve_left (inj.ne ik.symm))).symm
  obtain ⟨i,j,ij,n1,n2⟩ := selectPair (bad r) (bad s) (unique hr) (unique hs)
  exact prepare pair H hn hr hs rs ij n1 n2

end
end V6.Arms



