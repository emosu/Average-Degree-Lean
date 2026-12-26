import V6.FailPrefix
namespace V6.Persist
open Color Row Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
  {x y z v u t : V} {e a i c ξ : Fin D} {j l : ℕ} {fixed : Bool}
  {A I H O W F : Finset (Fin D)}

omit [Fintype V] in
theorem enlarge (h : P.levelMove x y a e fixed A I j F) :
    P.levelMove x y a e fixed A I (j+1) F := by
  obtain ⟨v,ed,K,ka,ke,dis,out,ins,m⟩ := h
  exact ⟨v,ed,K,ka,ke,dis,by omega,fun f => Nat.le.step (ins f),m⟩

theorem monotone (P : Color V D) (x y : V) (e : Fin D) (fixed : Bool)
    (A I : Finset (Fin D)) (j : ℕ) :
    P.failures x y e fixed A I (j+1) ⊆ P.failures x y e fixed A I j := by
  intro u hu
  obtain ⟨a,ed,n,cond⟩ := (mem_filter.mp hu).2
  exact mem_filter.mpr ⟨mem_univ _,a,ed,fun s =>
    n ⟨enlarge s.1,fun c hc => enlarge (s.2 c hc)⟩,cond⟩

theorem failure_cap (P : Color V D) (x y : V) (e : Fin D) (fixed : Bool)
    (A I : Finset (Fin D)) (j : ℕ) : (P.failures x y e fixed A I j).card ≤ D := by
  let S := P.failures x y e fixed A I j
  have lab (t : V) (h : t ∈ S) : ∃ c, P.edge y t c := by
    obtain ⟨c,ed,_⟩ := (mem_filter.mp h).2
    exact ⟨c,ed⟩
  have sub : S.card ≤ (univ : Finset (Fin D)).card :=
    card_le_card_of_injOn (fun t => if h : t ∈ S then (lab t h).choose else e)
      (fun _ _ => mem_univ _) (by
        intro u hu v hv eq
        simp only [dif_pos (show u ∈ S from hu),dif_pos (show v ∈ S from hv)] at eq
        have q := (lab u hu).choose_spec
        rw [eq] at q
        exact P.det q (lab v hv).choose_spec)
  rwa [card_univ,Fintype.card_fin] at sub

omit [Fintype V] in
theorem telescope {b : ℕ → ℝ} (hl : 0 < l) (hd : ∀ i, b i ≤ D) (hn : ∀ i, 0 ≤ b i) :
    ∃ j : ℕ, l/2 ≤ j ∧ j < l ∧ b j ≤ b (j+1) + 2*(D:ℝ)/l := by
  let m := l/2
  let t := 2*(D:ℝ)/l
  have lp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have tp : 0 ≤ t := by unfold t; positivity
  have h : m < l := by unfold m; omega
  by_contra! fail
  have base : b (m+1)+t < b m := fail m le_rfl h
  have step : ∀ n : ℕ, m+n+1 ≤ l → b (m+n+1)+((n:ℝ)+1)*t < b m := by
    intro n
    induction n with
    | zero => simpa using (fun _ : m+1 ≤ l => base)
    | succ n ih =>
      intro le
      have f : b (m+n+1+1)+t < b (m+n+1) := fail (m+n+1) (by omega) (by omega)
      rw [Nat.cast_succ,← Nat.add_assoc m n 1]
      linarith only [f,ih (by omega)]
  let n := l-m-1
  have eq : m+n+1=l := by unfold n; omega
  have key := step n eq.le
  rw [eq] at key
  have low : (l:ℝ) ≤ 2*((n:ℝ)+1) := by
    exact_mod_cast (by unfold n m; omega : l ≤ 2*(n+1))
  have et : l*t = 2*(D:ℝ) := mul_div_cancel₀ _ lp.ne'
  linarith only [key,mul_le_mul_of_nonneg_right low tp,et,hd m,hn l]

theorem choose_level (P : Color V D) (x y : V) (e : Fin D) (fixed : Bool)
    (A I : Finset (Fin D)) (hl : 0 < l) :
    ∃ j : ℕ, l/2 ≤ j ∧ j < l ∧
      mean (fun q : Space P x y => ((q.val.failures x y e fixed A I j).card:ℝ)) ≤
      mean (fun q : Space P x y => ((q.val.failures x y e fixed A I (j+1)).card:ℝ)) + 2*D/l := by
  apply telescope (b:=fun j => mean (fun q : Space P x y =>
    ((q.val.failures x y e fixed A I j).card:ℝ))) (D:=D) hl
  · exact fun _ => mean_le_const fun q => Nat.cast_le.mpr (failure_cap _ _ _ _ _ _ _ _)
  · exact fun _ => div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)

end
end V6.Persist