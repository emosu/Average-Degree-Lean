import V6.L01Flip
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! First count the triples with last color equal to the mark color
whose terminal sees the auxiliary color. Every such triple has many
images with this color missing, and each inverse consumes a seen color. -/
namespace V6.LCount
open Color Graph Graph.Chain Loss Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {Q : Space P x y} {a e b i : Fin D}

def eq01 (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  (N01 P x y e t).filter fun u => u.2.c = u.2.a

def missing01 (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  (eq01 P x y e t).filter fun u => u.1.val.miss t e

def seeing01 (P : Color V D) (x y : V) (e : Fin D) (t : V) :=
  (eq01 P x y e t).filter fun u => ¬u.1.val.miss t e

abbrev Offered (P : Color V D) (x y : V) := Σ _ : Obs P x y, Fin D

def etaChoices (S : Finset (Obs P x y)) (t : V) : Finset (Offered P x y) :=
  S.sigma fun u => common u.1 t

def targets (S : Finset (Obs P x y)) (t : V) : Finset (Offered P x y) :=
  S.sigma fun u => seenA u.1 t

theorem k_choices (h : AtT G P x y e t) (S : Finset (Obs P x y)) :
    (D - G.deg x - G.deg t) * S.card ≤ (etaChoices S t).card := by
  rw [etaChoices,card_sigma,Nat.mul_comm]
  simpa only [sum_const,smul_eq_mul] using
    (sum_le_sum (s := S) fun u _ => common_many h u.1)

private def first (e : Fin D) (t : V) (u : Offered P x y) : Offered P x y :=
  ⟨(flipAt u.2 e t u.1.1,u.1.2),u.2⟩

omit [Fintype V] in
private theorem first_inv (e : Fin D) (t : V) : Function.Involutive (first (P := P) (x := x) (y := y) e t) := by
  rintro ⟨⟨Q,r⟩,i⟩
  simp only [first,flip_inv i e t Q]

private theorem first_image (h : AtT G P x y e t) (u : Offered P x y)
    (hu : u ∈ etaChoices (seeing01 P x y e t) t) :
    first e t u ∈ targets (missing01 P x y e t) t := by
  rcases u with ⟨⟨Q,r⟩,i⟩
  simp only [etaChoices,mem_sigma,seeing01,eq01,mem_filter,N01,mem_rows,common,mem_inter] at hu
  obtain ⟨⟨⟨⟨l,hb,hc⟩,ca⟩,s⟩,ix,it⟩ := hu
  have mi := (Q.property.2.1 i).mpr (mem_missing.mp ix)
  have me := (Q.property.2.2 e).mpr h.my
  have mt := mem_missing.mp it
  obtain ⟨yy,_,_,m1,m2,keep⟩ := flip_eta (h.sample Q).B h.xt.symm h.ty mi me (.inl mt)
  have nc : r.c ≠ i := by intro he; exact mt ⟨r.w,Q.val.symm (he ▸ l.wt)⟩
  have na : r.c ≠ e := ca.symm ▸ h.not_e l.inside
  have nb := outside_ne hb ix
  have nl : Line (flipAt i e t Q) t r := ⟨l.inside,(yy _ _).mpr l.yz,
    (keep _ _ _ nb.1 nb.2).mpr l.zw,(keep _ _ _ nc na).mpr l.wt⟩
  simp only [first,targets,mem_sigma,missing01,eq01,mem_filter,N01,mem_rows,
    seenA,mem_compl,mem_missing]
  exact ⟨⟨⟨⟨nl,hb,hc⟩,ca⟩,m2.mpr mt⟩,fun h' => s (m1.mp h')⟩

theorem seeing_le_missing (h : AtT G P x y e t) :
    (seeing01 P x y e t).card ≤ (missing01 P x y e t).card := by
  have bounds : (etaChoices (seeing01 P x y e t) t).card ≤
      (targets (missing01 P x y e t) t).card :=
    card_le_card_of_injOn (first e t) (first_image h) (first_inv e t).injective.injOn
  rw [targets,card_sigma] at bounds
  simp_rw [seenA_card h] at bounds
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at bounds
  have bd := (k_choices h _).trans bounds
  have hd : G.deg t ≤ D - G.deg x - G.deg t := by
    have := h.low
    have := h.small
    omega
  exact le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hd).trans bd) (h.crit.deg_pos t)

end
end V6.LCount
