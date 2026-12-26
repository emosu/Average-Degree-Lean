import V6.RetainDispatchSets
import V6.LateSweep

/-! Section 5. For fixed labels the full preparation acts by a
permutation. The post-table losses can be counted without the original
restriction to a set of rows. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y z w t : V}
  {F Q T : Finset (Fin D)} {a e β g d l m : Fin D}

/-- The order here is conversion, then the two optional sweeps at g.
The free draws are fixed before the permutation is applied. -/
def postPerm (h : P.Blank x y) (hl : l ∈ P.missing x) (hm : m ∈ P.missing x)
    (g d : Fin D) : Equiv.Perm (Space P x y) :=
  if g ∈ P.missing x then
    if d ∈ P.missing x then Equiv.refl _ else perm h (mem_missing.mp hm) d
  else
    let p := if d ∈ P.missing x then Equiv.refl _ else perm h (mem_missing.mp hl) d
    (p.trans (perm h (mem_missing.mp hl) g)).trans (perm h (mem_missing.mp hm) g)

theorem postPerm_val (h : P.Blank x y) (hl : l ∈ P.missing x) (hm : m ∈ P.missing x)
    (g d : Fin D) (R : Space P x y) :
    (postPerm h hl hm g d R).val = post R.val x g d l m := by
  have eq : R.val.missing x = P.missing x := by
    ext c
    exact mem_missing.trans ((R.property.2.1 _).trans mem_missing.symm)
  unfold postPerm post finish Row.convert
  rw [eq]
  by_cases go : g ∈ P.missing x <;> by_cases dout : d ∈ P.missing x <;>
    simp only [go,dout,if_true,if_false] <;> rfl

variable [Fintype V]

theorem sum_post {α : Type*} [AddCommMonoid α] (h : P.Blank x y)
    (hl : l ∈ P.missing x) (hm : m ∈ P.missing x) (g d : Fin D) (f : Color V D → α) :
    (∑ R : Space P x y, f (post R.val x g d l m)) = ∑ R : Space P x y, f R.val := by
  simpa only [postPerm_val] using (Equiv.sum_comp (postPerm h hl hm g d)
    (fun R : Space P x y => f R.val))

/-- Original colors g and c recover w and z from t, so the map to a
loss indexed by (c,t) is injective. The restriction S may depend on P. -/
theorem late_sum (P : Color V D) (x : V) (e g d l m : Fin D) (S : Finset V) :
    (∑ z ∈ S, (lateSet P x z e g d l m).card) ≤
    ∑ c ∈ ((P.outside x e).erase g).erase d, (Late.lost (post P x g d l m) x c m l).card := by
  let A := S.sigma fun z => lateSet P x z e g d l m
  let C := ((P.outside x e).erase g).erase d
  let B := C.sigma fun c => Late.lost (post P x g d l m) x c m l
  have witness (p : Σ _ : V, V) (hp : p ∈ A) :
      ∃ c ∈ C, p.2 ∈ Late.lost (post P x g d l m) x c m l ∧
        ∃ w, P.edge p.1 w c ∧ P.edge w p.2 g := by
    obtain ⟨tx,c,co,cg,cd,w,zw,wt,_,_,mt,loss⟩ := (mem_filter.mp (mem_sigma.mp hp).2).2
    exact ⟨c,mem_erase.mpr ⟨cd,mem_erase.mpr ⟨cg,co⟩⟩,
      mem_filter.mpr ⟨mem_univ _,tx,mt,loss⟩,w,zw,wt⟩
  let color (p : Σ _ : V, V) := if h : p ∈ A then (witness p h).choose else e
  have spec (p : Σ _ : V, V) (hp : p ∈ A) :
      color p ∈ C ∧ p.2 ∈ Late.lost (post P x g d l m) x (color p) m l ∧
        ∃ w, P.edge p.1 w (color p) ∧ P.edge w p.2 g := by
    simpa only [color,dif_pos hp] using (witness p hp).choose_spec
  have b : A.card ≤ B.card := by
    apply card_le_card_of_injOn (fun p => ⟨color p,p.2⟩)
    · intro p hp
      obtain ⟨hc,hl,_⟩ := spec p hp
      exact mem_sigma.mpr ⟨hc,hl⟩
    · rintro ⟨z,t⟩ hp ⟨z',t'⟩ hq eq
      have ht : t = t' := congrArg (fun p : Σ _ : Fin D, V => p.2) eq
      subst t'
      have hc : color ⟨z,t⟩ = color ⟨z',t⟩ := congrArg Sigma.fst eq
      obtain ⟨_,_,w,zw,wt⟩ := spec _ hp
      obtain ⟨_,_,u,zu,ut⟩ := spec _ hq
      have wu : w = u := P.det (P.symm wt) (P.symm ut)
      subst u
      rw [hc] at zw
      have zz : z = z' := P.det (P.symm zw) (P.symm zu)
      cases zz
      rfl
  simpa only [A,B,C,card_sigma] using b

end
end V6.DCount.Dispatch