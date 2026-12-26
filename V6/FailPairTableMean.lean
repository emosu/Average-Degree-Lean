import V6.FailPairTableStep

/-! The table estimate for prescribed d and g. Only exceptional
colors with a unique missing index can escape the preceding level. -/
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

variable {n : ℕ}

theorem tableRun_total (blank : P.Blank x y) (ha : A = P.missing x)
    (sub : I ⊆ A) (hm : 11 ≤ I.card)
    (do' : d ∈ Aᶜ) (go : g ∈ Aᶜ)
    (F : Space P x y → Fin D → V → Finset (V × V))
    (pr : ∀ Q, Prefix Q.val x y η A I n (F Q)) :
    (∑ Q : Space P x y, pairMean (tableRun Q.val x I (F Q) d g)) ≤
      ∑ Q : Space P x y, (prev Q.val x y η A I n *
        (1-pairMean (linked (restrictedRecord Q.val x A I g))) +
        2*(penultimate Q.val x A I).card/(I.card:ℝ)) := by
  let c : Outside P x := ⟨g,fun m => mem_compl.mp go (ha.symm ▸ mem_missing.mpr m)⟩
  let hi : ∀ c ∈ I, P.miss x c := fun _ h => mem_missing.mp (ha ▸ sub h)
  let s := trial blank I hi c
  let T := Late.fullTests P x y I
  let H := fun Q : Space P x y => prev Q.val x y η A I n
  let E := fun (Q : Space P x y) (i : I) => extra Q.val x A I i
  let cost := fun (Q : Space P x y) (i j : I) =>
    spent₁ s T H E Q i j + spent₂ s T H E Q i j
  have step (i j : I) :
      (∑ Q : Space P x y, tableRun Q.val x I (F Q) d g i j) ≤
        ∑ Q : Space P x y, cost Q i j := by
    rw [← Equiv.sum_comp (perm blank (hi _ i.property) d) (fun Q => cost Q i j)]
    exact sum_le_sum fun Q _ => table_step blank ha sub hm do' go F pr Q i j
  have h₂ : 2 ≤ Fintype.card I := by rw [Fintype.card_coe]; omega
  have le := pairMean_mono h₂ (fun i j _ => step i j)
  rw [pairMean_sum (fun Q => tableRun Q.val x I (F Q) d g),pairMean_sum cost] at le
  have cmp := cost_total s T H E h₂ (fun _ => Nat.cast_nonneg _)
    (fun _ _ => Nat.cast_nonneg _) (Late.all_capacity _)
  refine le.trans (cmp.trans ?_)
  refine sum_le_sum fun Q _ => ?_
  have eq : restrictedRecord Q.val x A I g = s.a Q := by
    funext i
    rw [restrictedRecord,if_neg (mem_compl.mp go)]
    rfl
  rw [eq,Loss.d,Fintype.card_coe]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exception_total hm Q.val x A) (by norm_num))
    (Nat.cast_nonneg _))

end
end V6.FailWalk
