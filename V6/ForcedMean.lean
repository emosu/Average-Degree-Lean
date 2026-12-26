import V6.ConcentrationMean
import V6.FanBounds

/-!
The mean number of missing inside colors in the fixed range in Lemma 6.2.
All expectations are uniform over the specified coloring space.
-/
namespace V6.Color
open Finset Real Loss
open scoped Classical
noncomputable section

variable {V : Type} {Δ : ℕ} {P : Color V Δ} {x y : V}

section Average
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem mean_linear_bound (Z D S : Ω → ℝ) (a b : ℝ)
    (h : ∀ ω, Z ω ≤ D ω + a*S ω + b) :
    mean Z ≤ mean D + a*mean S + b := by
  have hp : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hz := sum_le_sum (s := univ) fun ω _ => h ω
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at hz
  unfold mean
  rw [div_le_iff₀ hp,add_mul,add_mul,div_mul_cancel₀ _ hp.ne',mul_assoc a,
    div_mul_cancel₀ _ hp.ne']
  linarith only [hz]

omit [Nonempty Ω] in
theorem mean_finsum {I : Type*} (T : Finset I) (X : Ω → I → ℝ) :
    mean (fun ω => ∑ i ∈ T, X ω i) = ∑ i ∈ T, mean (fun ω => X ω i) := by
  unfold mean
  rw [sum_comm,sum_div]

theorem mean_le_const {X : Ω → ℝ} {b : ℝ} (h : ∀ ω, X ω ≤ b) : mean X ≤ b := by
  have hp : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using
    (sum_le_sum (s := univ) (fun ω _ => h ω))

end Average
variable [Fintype V]

/-- Double count vertex-color incidences. Neither endpoint of the blank
belongs to the summation domain. -/
theorem sum_allNbr (w : V) (Q : Space P x y) :
    (∑ i, Q.val.missesOn (P.allNbr x y w) i) =
    ∑ v ∈ P.allNbr x y w, ((Δ - P.deg x y v : ℕ) : ℝ) := by
  let T := P.allNbr x y w
  have h : (∑ i, Q.val.missesOn T i) = ∑ v ∈ T, ((Q.val.missing v).card:ℝ) := by
    have count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
        ((s.filter p).card:ℝ) = ∑ a ∈ s, if p a then (1:ℝ) else 0 := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp only [missesOn,missing,count]
    exact sum_comm
  rw [h]
  apply sum_congr rfl
  intro v hv
  obtain ⟨_,hx,hy⟩ := (mem_filter.mp hv).2
  have eq : Q.val.deg x y v = P.deg x y v := by
    have he : Q.val.aug x y v = P.aug x y v := by
      funext u
      simp [aug,Q.property.1]
    rw [deg,deg,he]
  rw [missing_card_other hx hy,eq]

theorem one_inside_mean (h : Blank P x y) (hd : 2 ≤ Δ)
    (good : (∑ v ∈ P.allNbr x y y, ((Δ - P.deg x y v : ℕ) : ℝ)) ≤ (Δ:ℝ)*log Δ)
    (i : Fin Δ) :
    mean (fun Q : Space P x y => Q.val.missesOn (P.allNbr x y y) i) ≤ log Δ + 13*√(Δ:ℝ) := by
  let N := fun (Q : Space P x y) (j : Fin Δ) => Q.val.missesOn (P.allNbr x y y) j
  have h₁ (j : Fin Δ) : mean (fun Q => N Q i) ≤ mean (fun Q => N Q j) + 13*√(Δ:ℝ) := by
    have hx := mean_linear_bound (fun Q => N Q i) (fun Q => N Q j)
      (fun Q => |N Q i - N Q j|) 1 0 (fun Q => by linarith only [le_abs_self (N Q i-N Q j)])
    have hy : mean (fun Q => |N Q i - N Q j|) ≤ 13*√(Δ:ℝ) := lemma_6_1_mean h y i j hd
    linarith only [hx,hy]
  have h₂ : ∑ j, mean (fun Q => N Q j) ≤ (Δ:ℝ)*log Δ := by
    rw [←mean_finsum univ N]
    apply mean_le_const
    intro Q
    exact (sum_allNbr y Q).le.trans good
  have h₃ := sum_le_sum (s := univ) (fun j _ => h₁ j)
  rw [sum_const,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h₃
  have hp : (0:ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  change mean (fun Q => N Q i) ≤ _
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₂,h₃]

theorem forced_inside_mean (h : Blank P x y) (hd : 2 ≤ Δ)
    (good : (∑ v ∈ P.allNbr x y y, ((Δ - P.deg x y v : ℕ) : ℝ)) ≤ (Δ:ℝ)*log Δ) :
    mean (fun Q : Space P x y => ∑ i ∈ P.missing x, Q.val.missesOn (P.allNbr x y y) i) ≤
      ((P.missing x).card:ℝ)*(log Δ + 13*√(Δ:ℝ)) := by
  rw [mean_finsum (P.missing x) (fun Q : Space P x y => Q.val.missesOn (P.allNbr x y y))]
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := P.missing x) (fun i _ => one_inside_mean h hd good i))

theorem forced_inside_good (h : Blank P x y) (hd : 2 ≤ Δ)
    (good : (∑ v ∈ univ.filter (P.aug x y y), ((Δ - P.deg x y v : ℕ) : ℝ)) ≤
      (Δ:ℝ)*log Δ) :
    mean (fun Q : Space P x y => ∑ i ∈ P.missing x, Q.val.missesOn (P.allNbr x y y) i) ≤
      ((P.missing x).card:ℝ)*(log Δ + 13*√(Δ:ℝ)) := by
  apply forced_inside_mean h hd
  apply le_trans _ good
  apply sum_le_sum_of_subset_of_nonneg
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩
  · exact fun _ _ _ => Nat.cast_nonneg _

theorem forced_inside_graph {G : Graph V} (h : Blank P x y) (hd : 2 ≤ Δ)
    (graph : ∀ u v, P.aug x y u v ↔ G.adj u v)
    (good : (∑ v ∈ G.N y, (G.p Δ v:ℝ)) ≤ (Δ:ℝ)*log Δ) :
    mean (fun Q : Space P x y => ∑ i ∈ P.missing x, Q.val.missesOn (P.allNbr x y y) i) ≤
      ((P.missing x).card:ℝ)*(log Δ + 13*√(Δ:ℝ)) := by
  apply forced_inside_good h hd
  have eq (v : V) : P.aug x y v = G.adj v := funext fun w => propext (graph v w)
  simp only [deg,eq]
  exact good

end
end V6.Color
