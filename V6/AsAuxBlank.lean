import V6.AsAuxBase
import V6.FailFixedRate

/-! The count at a good neighbor includes the original vertex, the
marks, the failures and the remaining vertices with destinations. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ} {x y z : V}
    {P : Color V D} {e : Fin D} {I : Finset (Fin D)} {ε : ℝ}

namespace Aux

open FailWalk

theorem price_nn (hd : 20 ≤ D) : 0 ≤ priceError D 13 :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))) (by positivity)))
    (Nat.cast_nonneg _)

theorem neighbor_price (h : G.Critical D) (hd : 20 ≤ D) (f : Frame G P x y)
    (good : Tp G D y ≤ Real.log D) (size : G.p D x ≤ 12) (he : P.miss y e)
    (sub : I ⊆ P.missing x) (hi : 0 < I.card) (l : ℕ) :
    mean (fun Q : Space P x y =>
      (∑ z ∈ Q.val.failures x y e true (P.missing x) I l, (G.p D z:ℝ))/D) ≤
      1 + priceError D 13 := by
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  have small : (∑ v ∈ P.allNbr x y y, ((D - P.deg x y v : ℕ):ℝ)) ≤ D*Real.log D := by
    simp only [f.deg]
    rw [mul_comm]
    refine le_trans ?_ ((div_le_iff₀ dp).mp good)
    exact sum_le_sum_of_subset_of_nonneg (fun t ht => mem_N.mpr
      ((f.E _ _).mp (mem_filter.mp ht).2.1)) (fun _ _ _ => Nat.cast_nonneg _)
  have ex (Q : Space P x y) := level_fails (fixed:=true) (f.B.transfer Q.property.1)
    (DCount.space_A Q).symm sub (by simp) ((Q.property.2.2 _).mpr he) l
  choose W assess _ using ex
  have bound := fixed_bound f.B (by omega) small (fun p => (p:ℝ)) (fun _ => le_rfl)
    (fun _ => I) (fun Q => Q.val.failures x y e true (P.missing x) I l)
    W (fun _ => hi) assess
  simp only [f.deg] at bound
  have fc : mean (fun Q : Space P x y => ((Q.val.forcedSet true (P.missing x)
      (Q.val.failures x y e true (P.missing x) I l) (W Q)).card:ℝ)) ≤ D :=
    mean_le_const fun Q => Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin D).le)
  have sz : ((P.missing x).card:ℝ) ≤ 13 := by
    rw [start_card h f]
    exact_mod_cast (show G.p D x + 1 ≤ 13 by omega)
  have lg := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega) : (1:ℝ) ≤ D)
  rw [mean_div]
  refine (div_le_div_of_nonneg_right (bound.trans (add_le_add fc
    (mul_le_mul_of_nonneg_right sz (by positivity)))) dp.le).trans_eq ?_
  rw [add_div,div_self dp.ne']
  unfold priceError
  norm_num

theorem remaining (f : Frame G P x y) (Z : Finset V) :
    (G.N y \ insert x (P.marks x y ∪ Z)).card ≤ (P.destSet x y Z).card := by
  let X := G.N y \ insert x (P.marks x y ∪ Z)
  have ex (z : V) (hz : z ∈ X) :
      ∃ v ∈ P.destSet x y Z, ∃ g, P.edge x v g ∧ P.edge y z g := by
    obtain ⟨hy,no⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_union,not_or] at no
    obtain ⟨g,yg⟩ : P.adj y z := by
      rcases (f.E _ _).mpr (mem_N.mp hy) with a|a|a
      · exact a
      · exact (f.B.ne a.1.symm).elim
      · exact (no.1 a.1).elim
    have seen : P.sees x g := by
      by_contra miss
      exact no.2.1 (mem_filter.mpr ⟨mem_univ _,g,miss,yg⟩)
    obtain ⟨v,xg⟩ := seen
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,g,xg,fun u hu ug => no.2.2 (P.det ug yg ▸ hu)⟩,
      g,xg,yg⟩
  refine card_le_card_of_injOn (fun z => if h : z ∈ X then (ex z h).choose else x) ?_ ?_
  · intro z hz
    simp only [dif_pos (show z ∈ X from hz)]
    exact (ex z hz).choose_spec.1
  intro z hz u hu eq
  simp only [dif_pos (show z ∈ X from hz),dif_pos (show u ∈ X from hu)] at eq
  obtain ⟨g,xg,yg⟩ := (ex z hz).choose_spec.2
  obtain ⟨i,xi,yi⟩ := (ex u hu).choose_spec.2
  rw [eq] at xg
  exact P.det ((P.uniq xg xi) ▸ yg) yi

theorem neighbor_point (h : G.Critical D) (f : Frame G P x y)
    (size : G.p D x ≤ 12) (Z : Finset V) :
    T G D (auxF G D) y ≤ Weights.σ * ((∑ z ∈ Z, (G.p D z:ℝ))/D) +
      Weights.H * spot D (P.destSet x y Z) + 28/D := by
  let K := insert x (P.marks x y)
  let A := G.N y \ insert x (P.marks x y ∪ Z)
  have sz : K.card ≤ 14 := by
    refine (card_insert_le _ _).trans ?_
    rw [marks_card f.B,start_card h f]
    omega
  have sub : G.N y ⊆ (Z ∪ A) ∪ K := by
    simp only [A,K,Finset.subset_iff,mem_union,mem_insert,mem_sdiff]
    tauto
  have pn (z : V) (_ : z ∈ (Z ∪ A) ∪ K) : 0 ≤ auxF G D z := (F_bounds G D z).1
  have total := sum_le_sum_of_subset_of_nonneg (f:=auxF G D) sub (fun t ht _ => pn t ht)
  have bnd (S : Finset V) :
      (∑ z ∈ S, auxF G D z) ≤ Weights.H*S.card := by
    rw [mul_comm,← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun z _ => (F_bounds G D z).2.2
  have k := (bnd K).trans (mul_le_mul constants.2.2.2
    (by exact_mod_cast sz : (K.card:ℝ) ≤ 14) (Nat.cast_nonneg _) (by norm_num))
  have a := (bnd A).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (remaining f Z))
    constants.2.2.1)
  have t : (∑ z ∈ Z, auxF G D z) ≤ Weights.σ * ∑ z ∈ Z, (G.p D z:ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun z _ => (F_bounds G D z).2.1.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) constants.1)
  have comb (U W : Finset V) :
      (∑ z ∈ U ∪ W, auxF G D z) ≤ (∑ z ∈ U, auxF G D z) + ∑ z ∈ W, auxF G D z :=
    (le_add_of_nonneg_right (sum_nonneg (s:=U ∩ W) fun z _ =>
      (F_bounds G D z).1)).trans_eq sum_union_inter
  have all := total.trans ((comb _ _).trans (add_le_add ((comb _ _).trans (add_le_add t a)) k))
  simpa only [T,spot,add_div,mul_div_assoc,show (2:ℝ)*14 = 28 by norm_num] using
    div_le_div_of_nonneg_right all (Nat.cast_nonneg (α:=ℝ) D)

end Aux
end
end V6.Asym
