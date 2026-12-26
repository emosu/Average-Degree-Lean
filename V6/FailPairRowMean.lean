import V6.FailPairRowBase

namespace V6.FailWalk
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t u : V}
    {d i η : Fin D} {A I : Finset (Fin D)}
    {Z S : Finset V} {W : V → Finset (Fin D)}
    {G : Graph V} {R : Fin D → V → Finset (V × V)} {r b ω : ℝ}
open Row DCount
variable {z w : V} {β g j : Fin D} {p : V × V}
open Loss
variable {F : Space P x y → Fin D → V → Finset (V × V)}

theorem sum_pair {J B : Type} [Fintype J] [DecidableEq J] (S : Finset B)
    (f : B → J → J → ℝ) :
    ∑ p ∈ S, pairMean (f p) = pairMean fun i j => ∑ p ∈ S, f p i j := by
  simp only [pairMean, pairSum_eq, ← sum_div, ← sum_sub_distrib]
  congr 1
  simp only [sum_sub_distrib]
  rw [sum_comm,sum_comm (f:=fun p i => f p i i)]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

theorem walk_comm {B : Type} (S : Finset B) (r : V → Finset (V × V))
    (f : V → V × V → B → ℝ) :
    (∑ t, ∑ p ∈ r t, ∑ b ∈ S, f t p b) =
      ∑ b ∈ S, ∑ t, ∑ p ∈ r t, f t p b := by
  rw [sum_comm (s:=S)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem rowRun_eq (P : Color V D) (x : V) (A I : Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) :
    testSum A R (rowCost P x A I) =
    ∑ d ∈ Aᶜ, ∑ g ∈ Aᶜ, ∑ β ∈ Aᶜ, pairMean (rowRun P x I R d g β) := by
  unfold testSum rowCost
  refine sum_congr rfl fun d _ => ?_
  rw [walk_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [walk_comm]
  refine sum_congr rfl fun β _ => ?_
  unfold lostRow
  simp_rw [rate_filter]
  simp_rw [sum_pair]
  rfl

theorem rowRun_total (blank : P.Blank x y) (ha : A = P.missing x)
    (sub : I ⊆ A) (hm : 2 ≤ I.card)
    (go : g ∈ Aᶜ) (bo : β ∈ Aᶜ) (d : Fin D)
    (F : Space P x y → Fin D → V → Finset (V × V)) :
    (∑ Q : Space P x y, pairMean (rowRun Q.val x I (F Q) d g β)) ≤
      ∑ Q : Space P x y, (1 -
        pairMean (linked (restrictedRecord Q.val x A I β))) := by
  have hi : ∀ c ∈ I, P.miss x c := fun _ h => mem_missing.mp (ha ▸ sub h)
  let c : Outside P x := ⟨β,fun m => mem_compl.mp bo (ha.symm ▸ mem_missing.mpr m)⟩
  have h₂ : 2 ≤ Fintype.card I := by rwa [Fintype.card_coe]
  let s := trial blank I hi c
  let T := Late.fullTests P x y I
  have step (i j : I) :
      (∑ Q : Space P x y, rowRun Q.val x I (F Q) d g β i j) ≤
        ∑ Q : Space P x y, losses s T Q j i := by
    let π := Dispatch.postPerm blank (mem_missing.mpr (hi _ i.property))
      (mem_missing.mpr (hi _ j.property)) g d
    rw [← Equiv.sum_comp π (fun Q => losses s T Q j i)]
    refine sum_le_sum fun Q _ => (rowRun_le _ _ _ _ _ _ _ _ _).trans ?_
    have eq : (π Q).val = finish Q.val x d i g j := by
      have ga : g ∉ P.missing x := ha ▸ mem_compl.mp go
      unfold π
      rw [Dispatch.postPerm_val,Dispatch.post,space_A,if_neg ga]
    have hh := Late.lost_le blank c (π Q) hi j i
    rw [eq] at hh
    exact hh
  have sc := total_cost s T (fun _ => 1) h₂ (fun _ => zero_le_one) (Late.all_capacity _)
  have cap := pairMean_mono h₂ (fun i j _ => step i j)
  rw [← pairMean_sum (fun Q : Space P x y => rowRun Q.val x I (F Q) d g β)]
  rw [← pairMean_sum (losses s T)] at sc
  rw [pairMean_comm (fun i j => ∑ Q, losses s T Q i j)] at cap
  refine cap.trans ?_
  refine sc.trans_eq ?_
  refine sum_congr rfl fun Q _ => ?_
  rw [one_mul]
  have ec : restrictedRecord Q.val x A I β = s.a Q := by
    funext i
    rw [restrictedRecord,if_neg (mem_compl.mp bo)]
    rfl
  rw [ec]

end
end V6.FailWalk
