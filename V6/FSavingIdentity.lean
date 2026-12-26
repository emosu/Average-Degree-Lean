import V6.FSavingNet
import V6.ForcedPairs

/-! The pair mass B is the normalized linked count with the compulsory
color e removed. The term for e is exactly one in every coloring. -/
namespace V6.DCount.Saving
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y : V} {e c : Fin D}

theorem freq_identity (hc : c ∉ P.missing x) (hk : 2 ≤ (P.missing x).card) (t : V) :
    Loss.d ↥(P.missing x) * Loss.freq (P.pathRecord x (P.missing x) c) t = N P x c t := by
  have h2 : 2 ≤ Fintype.card ↥(P.missing x) := by rwa [Fintype.card_coe]
  have hd := (lt_trans zero_lt_one (Loss.one_lt_d h2)).ne'
  rw [Loss.freq_eq_card,mul_div_cancel₀ _ hd]
  unfold N
  congr 1
  apply card_bij (fun i _ => i.val)
  · intro i hi
    have h := (mem_filter.mp hi).2
    rw [pathRecord,if_neg hc] at h
    exact mem_filter.mpr ⟨i.property,h⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    refine ⟨⟨i,h1⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rwa [pathRecord,if_neg hc]

theorem pair_identity (hc : c ∉ P.missing x) (hk : 2 ≤ (P.missing x).card) :
    Loss.pairMean (Loss.linked (P.pathRecord x (P.missing x) c)) =
      ∑ t, pair (P.missing x).card (N P x c t) := by
  rw [Loss.linked_expect (by rwa [Fintype.card_coe])]
  refine sum_congr rfl fun t _ => ?_
  rw [freq_identity hc hk t]
  simp only [Loss.norm,Loss.d,Fintype.card_coe,pair]

theorem B_identity (h : P.Blank x y) (he : P.miss y e) (hk : 2 ≤ (P.missing x).card) :
    B P x e (P.missing x).card = (Loss.C (P.pathRecord x (P.missing x)) - 1) / D := by
  have h2 : 2 ≤ Fintype.card ↥(P.missing x) := by rwa [Fintype.card_coe]
  let L := fun c => Loss.pairMean (Loss.linked (P.pathRecord x (P.missing x) c))
  have hx : ¬ P.miss x e := fun m => h.block.disj h.ne h.empty m he
  have hy (i : P.missing x) : P.pathRecord x (P.missing x) e i = some y := by
    have hi := mem_missing.mp i.property
    rw [pathRecord,if_neg (mt mem_missing.mp hx)]
    exact record_of hi hx h.ne.symm (h.block.linked h.ne h.empty hi he) he
  have he' : L e = 1 := by
    have hh : Loss.linked (P.pathRecord x (P.missing x) e) = fun _ _ => 1 := by
      funext i j
      rw [Loss.linked_some _ (hy i),if_pos (hy j)]
    unfold L
    rw [hh,Loss.pairMean_unif h2]
  have hsub : P.outside x e ⊆ univ.erase e := fun c hc =>
    mem_erase.mpr ⟨(mem_filter.mp hc).2.2,mem_univ c⟩
  have ho : ∑ c ∈ P.outside x e, L c = ∑ c ∈ univ.erase e, L c := by
    apply sum_subset hsub
    intro c hc hn
    have hi : c ∈ P.missing x := by
      by_contra hg
      exact hn (mem_filter.mpr ⟨mem_univ _,mt mem_missing.mpr hg,(mem_erase.mp hc).1⟩)
    have hh : Loss.linked (P.pathRecord x (P.missing x) c) = fun _ _ => 0 := by
      funext i j
      exact Loss.linked_none _ (by rw [pathRecord,if_pos hi])
    unfold L
    rw [hh,Loss.pairMean_unif h2]
  have ht : Loss.C (P.pathRecord x (P.missing x)) = 1 + ∑ c ∈ P.outside x e, L c := by
    rw [Loss.C_sum,ho,← he']
    exact (add_sum_erase univ L (mem_univ e)).symm
  rw [B,ht,add_sub_cancel_left]
  congr 1
  refine sum_congr rfl fun c hc => ?_
  exact (pair_identity (mt mem_missing.mp (mem_filter.mp hc).2.1) hk).symm

end
end V6.DCount.Saving
