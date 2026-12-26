import V6.FailFrequency
import V6.FanStep
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}

def within (G : Graph V) (S : Finset V) (R : Fin D → V → Finset (V × V)) :=
  ∀ ξ t, ∀ p ∈ R ξ t, p.1 ∈ S ∧ G.adj p.1 p.2 ∧ G.adj p.2 t

theorem test_cap (crit : G.Critical D) (ok : within G S R) (ξ : Fin D) (t : V) :
    ((R ξ t).card:ℝ) ≤ S.card*(D:ℝ) := by
  have inj : (R ξ t).card ≤ (S.sigma (fun u => G.N u)).card := by
    refine card_le_card_of_injOn (fun p => ⟨p.1,p.2⟩) ?_ ?_
    · intro p hp
      have q := ok ξ t p hp
      exact mem_sigma.mpr ⟨q.1,Graph.mem_N.mpr q.2.1⟩
    · rintro ⟨u,w⟩ _ ⟨a,b⟩ _ h
      cases h
      rfl
  rw [card_sigma] at inj
  have c : ∑ u ∈ S, (G.N u).card ≤ S.card * D := by
    simpa using (sum_le_sum (s:=S) fun u _ => (show (G.N u).card ≤ D from crit.cap u))
  exact_mod_cast inj.trans c

def f₁ (P : Color V D) (x : V) (A I : Finset (Fin D)) (ξ : Fin D) (t : V) :=
  freq (fun i : I => if ξ ∈ A then none else P.record x i ξ) t

theorem f₁_inside (hξ : ξ ∈ A) : f₁ P x A I ξ t = 0 := by
  simp [f₁,hξ,freq,hit]

theorem first_total (crit : G.Critical D) (ok : within G S R) (P : Color V D) (x : V)
    (A I : Finset (Fin D)) :
    (∑ ξ, ∑ t, ((R ξ t).card:ℝ) * f₁ P x A I ξ t) ≤
      ((D-A.card:ℕ):ℝ) * (S.card*(D:ℝ)) := by
  have each (ξ : Fin D) : ∑ t, ((R ξ t).card:ℝ) * f₁ P x A I ξ t ≤
      if ξ ∈ Aᶜ then S.card*(D:ℝ) else 0 := by
    split
    · refine (sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_right (test_cap crit ok ξ t)
          (show 0 ≤ f₁ P x A I ξ t from freq_pos _ _)).trans ?_
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) (total_freq _)
    · rename_i h
      have ha : ξ ∈ A := by simpa using h
      simp [f₁_inside ha]
  have p := sum_le_sum (s:=univ) fun ξ _ => each ξ
  rwa [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    card_compl,Fintype.card_fin] at p

end
end V6.FailWalk