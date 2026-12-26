import V6.L10
import Mathlib.Data.Nat.Sqrt
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a b c i j : Fin D} {Q : Space P x y} {r : Tag V D} {o : Obs P x y}

variable {n : ℕ}

/-- A small value of u forces many linked pairs. -/
theorem Setup.f24 (h : Setup G P x y e) : 24 ≤ D - G.deg x + 1 := by
  have := h.low
  have := h.large
  omega

theorem linked_many (h : AtT G P x y e t) (Q : Space P x y) (c : Fin D)
    (bound : (free Q t c).card ≤ Nat.sqrt (D - G.deg x + 1) + 1) :
    D - G.deg x + 1 ≤ 6 * (endpoints Q t c).card := by
  let f := D - G.deg x + 1
  have nf : 4 ≤ Nat.sqrt f := Nat.le_sqrt.mpr (by have := h.f24; unfold f; omega)
  have sq : 4 * Nat.sqrt f ≤ f :=
    (Nat.mul_le_mul_right _ nf).trans (Nat.sqrt_le _)
  have m := h.many Q
  have d := card_sdiff_add_card_inter (P.missing x ∩ Q.val.missing t) (endpoints Q t c)
  have l := card_le_card (show (P.missing x ∩ Q.val.missing t) ∩ endpoints Q t c ⊆
    endpoints Q t c from inter_subset_right)
  have hx := h.low
  have ht := h.small
  have hf := h.f24
  unfold free at bound
  unfold f at sq
  omega

def shortIm (P : Color V D) (x y : V) (e : Fin D) (t : V) (n : ℕ) :=
  (Imset P x y e t).filter fun o => (free o.1 t o.2.c).card ≤ n+1

def longIm (P : Color V D) (x y : V) (e : Fin D) (t : V) (n : ℕ) :=
  (Imset P x y e t).filter fun o => ¬ (free o.1 t o.2.c).card ≤ n+1

theorem im_partition (P : Color V D) (x y : V) (e : Fin D) (t : V) (n : ℕ) :
    (shortIm P x y e t n).card + (longIm P x y e t n).card = (Imset P x y e t).card :=
  filter_card_add_filter_neg_card_eq_card _

theorem longIm_bound (h : AtT G P x y e t) (n : ℕ) :
    n * (longIm P x y e t n).card ≤ (N11 P x y e t).card * (G.deg x - 2) := by
  apply le_trans (lowerHits t _ _)
  · apply upperHits h (fun b => b ∈ pal P x e)
    intro o ho
    have u := mem_rows.mp (mem_filter.mp (mem_filter.mp ho).1).1
    exact ⟨u.1,u.2.2,u.2.1⟩
  · intro o ho
    exact Nat.lt_of_not_ge (mem_filter.mp ho).2

def pay (P : Color V D) (x y : V) (e : Fin D) (t : V) (n : ℕ) :=
  ((shortIm P x y e t n) ×ˢ (univ : Finset (Fin D))).filter fun u =>
    u.2 ∈ endpoints u.1.1 t u.1.2.c

def jars (P : Color V D) (x y : V) (e : Fin D) (t : V) (n : ℕ) :=
  ((Cset P x y e t) ×ˢ (univ : Finset (Fin D))).filter fun u =>
    (free u.1.1 t u.1.2.1).card ≤ n+1 ∧ u.2 ∈ insert e (free u.1.1 t u.1.2.1)

theorem pay_le (P : Color V D) (x y : V) (e : Fin D) (t : V) (n : ℕ) :
    (pay P x y e t n).card ≤ (jars P x y e t n).card := by
  let record' := fun p : Obs P x y × Fin D => ((p.1.1,p.1.2.c,p.2),p.1.2.b)
  have info {o : Obs P x y} (ho : o ∈ shortIm P x y e t n) :
      Line o.1 t o.2 ∧ o.2.c ∉ pal P x e ∧ o.2.b ∈ insert e (free o.1 t o.2.c) := by
    obtain ⟨h₁,_⟩ := mem_filter.mp ho
    obtain ⟨h₂,mi,h₃⟩ := mem_filter.mp h₁
    obtain ⟨l,kb,kc⟩ := mem_rows.mp h₂
    refine ⟨l,kc,?_⟩
    rcases h₃ with eq|no
    · exact mem_insert.mpr (.inl eq)
    rcases mem_insert.mp kb with eq|inn
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_inter.mpr ⟨inn,mem_missing.mpr mi⟩,
      fun h' => no (mem_filter.mp h').2.2⟩)
  apply card_le_card_of_injOn record'
  · intro p hp
    obtain ⟨h₁,j⟩ := mem_filter.mp hp
    have ho := (mem_product.mp h₁).1
    have u := info ho
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,u.2.1,j⟩,mem_univ _⟩,(mem_filter.mp ho).2,u.2.2⟩
  · rintro ⟨⟨Q,r⟩,i⟩ m ⟨⟨Q',r'⟩,i'⟩ m' eq
    simp only [record',Prod.mk.injEq] at eq
    obtain ⟨⟨rfl,hc,rfl⟩,hb⟩ := eq
    have l : Line Q t r := (info (mem_product.mp (mem_filter.mp m).1).1).1
    have l' : Line Q t r' := (info (mem_product.mp (mem_filter.mp m').1).1).1
    have w := l.wt
    rw [hc] at w
    have ew := Q.val.det (Q.val.symm w) (Q.val.symm l'.wt)
    have z := l.zw
    rw [ew,hb] at z
    rw [l.ext l' (Q.val.det (Q.val.symm z) (Q.val.symm l'.zw)) ew]

theorem jars_le (P : Color V D) (x y : V) (e : Fin D) (t : V) (n : ℕ) :
    (jars P x y e t n).card ≤ (n+3)*(Cset P x y e t).card := by
  rw [jars,card_filter,sum_product,Nat.mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨Q,c,i⟩ _
  rw [← card_filter]
  by_cases h : (free Q t c).card ≤ n+1
  · apply le_trans (b := (insert e (free Q t c)).card)
    · exact card_le_card fun _ hu => (mem_filter.mp hu).2.2
    · exact (card_insert_le _ _).trans (by omega)
  · simp [h]

theorem shortIm_bound (h : AtT G P x y e t) (hn : n = Nat.sqrt (D - G.deg x + 1)) :
    (D - G.deg x + 1) * (shortIm P x y e t n).card ≤
      6 * (n+3) * (Cset P x y e t).card := by
  rw [Nat.mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_left 6 ((pay_le P x y e t n).trans (jars_le P x y e t n)))
  rw [pay,card_filter,sum_product,Finset.mul_sum,Nat.mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro o ho
  rw [← card_filter]
  dsimp only
  rw [filter_mem_eq_inter,univ_inter]
  exact linked_many h _ _ (hn ▸ (mem_filter.mp ho).2)

end
end V6.LCount
