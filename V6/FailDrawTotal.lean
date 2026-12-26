import V6.FailDrawFamily
import V6.FailSuccessTotal

/-! Every unpaid walk is a picked path. Reindex its actual usable draws
by its first vertex and last two vertices. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial FailDraw
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {L : V → ℝ} {α ε : ℝ}
  {R : Finset (Fin D)} {p : V × V}
namespace Data
variable (q : Data G P x y e false R l)

variable {U : Fin D → V → Finset (V × V)}

theorem usable_total (hk : 2 ≤ (P.missing x).card)
    (sub : ∀ d t, ∀ p ∈ U d t, p.1 ∈ q.S ∧ (p.2,t) ∈ q.paths p.1) :
    usableCount P x y e l q.W U ≤ q.successTotal := by
  let f (d : Fin D) (z : V) (p : V × V) :=
    avg (P.missing x) (usablePrice P x y e l q.W d p.2 (z,p.1))
  have exact_mass (z : V) (p : V × V) : (∑ d, f d z p) ≤ q.successMass z p := by
    unfold successMass successes
    refine sum_le_sum fun d _ => avg_mono hk fun i _ j _ => ?_
    unfold usablePrice
    split
    · next yes =>
        obtain ⟨a,β,g,yz,u⟩ := yes
        have eq : q.A z = a := edgeLabel_eq yz e
        rw [eq,edgeLabel_eq u.1.zw,edgeLabel_eq u.1.term.edge,if_pos u]
    exact ite_nonneg zero_le_one le_rfl
  let φ (a : Σ _ : V, V × V) : Σ _ : V, V × V := ⟨a.2.1,a.2.2,a.1⟩
  have inj : Function.Injective φ := by
    rintro ⟨t,z,w⟩ ⟨t',z',w'⟩ hp
    simp only [φ,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl,rfl⟩ := hp
    rfl
  have per (d : Fin D) :
      (∑ t, ∑ p ∈ U d t, avg (P.missing x) (usablePrice P x y e l q.W d t p)) ≤
      ∑ z ∈ q.S, ∑ p ∈ q.paths z, f d z p := by
    let T := univ.sigma (U d)
    have ss : T.image φ ⊆ q.S.sigma q.paths := by
      intro a m
      obtain ⟨b,hb,rfl⟩ := mem_image.mp m
      exact mem_sigma.mpr (sub _ _ _ (mem_sigma.mp hb).2)
    have val := sum_le_sum_of_subset_of_nonneg (f:=fun a => f d a.1 a.2) ss
      (fun _ _ _ => avg_nonneg hk fun _ _ _ _ => ite_nonneg zero_le_one le_rfl)
    rw [sum_image inj.injOn,show T = univ.sigma (U d) from rfl,sum_sigma,sum_sigma] at val
    exact val
  have h := sum_le_sum (s:=univ) fun d _ => per d
  rw [sum_comm (s:=univ) (t:=q.S)] at h
  refine h.trans (sum_le_sum fun z _ => ?_)
  rw [sum_comm]
  exact sum_le_sum fun p _ => exact_mass z p

end Data
end
end V6.FailCover
