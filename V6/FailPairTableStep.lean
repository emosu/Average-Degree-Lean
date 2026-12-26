import V6.FailPairTableBase

/-! At fixed outside d,g, change variables by the first conversion.
Its input and both prefix images belong to the original blank space. -/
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

theorem table_step (blank : P.Blank x y) (ha : A = P.missing x)
    (sub : I ⊆ A) (hm : 11 ≤ I.card)
    (do' : d ∈ Aᶜ) (go : g ∈ Aᶜ)
    (F : Space P x y → Fin D → V → Finset (V × V))
    (pr : ∀ Q, Prefix Q.val x y η A I n (F Q))
    (Q : Space P x y) (i j : I) :
    let c : Outside P x := ⟨g,fun m => mem_compl.mp go (ha.symm ▸ mem_missing.mpr m)⟩
    let hi : ∀ c ∈ I, P.miss x c := fun _ h => mem_missing.mp (ha ▸ sub h)
    let s := trial blank I hi c
    let T := Late.fullTests P x y I
    let H := fun Q : Space P x y => prev Q.val x y η A I n
    let E := fun (Q : Space P x y) (i : I) => extra Q.val x A I i
    let Q₁ := perm blank (hi _ i.property) d Q
    tableRun Q.val x I (F Q) d g i j ≤
      spent₁ s T H E Q₁ i j + spent₂ s T H E Q₁ i j := by
  intro c hi s T H E Q₁
  let Q₂ := s.sw i Q₁
  have aq : A = Q.val.missing x := ha.trans (space_A Q).symm
  let K : Finset (Fin D) := {i.val} ∪ {d,g}
  have o₁ : Off Q.val Q₁.val x K :=
    Off.sweep _ _ (by simp [K]) (by simp [K])
  have o₂ : Off Q.val Q₂.val x K := by
    have sw : Off Q₁.val Q₂.val x K :=
      Off.sweep (i:=i.val) (j:=g) _ _ (by simp [K]) (by simp [K])
    simpa only [union_idempotent] using o₁.join sw
  have pos (q : Space P x y) : 0 ≤ H q + E q i := by
    unfold H E prev extra
    positivity
  unfold spent₁ spent₂ tableRun
  refine charge_endpoint (pos Q₁) (pos Q₂) (fun t =>
    ⟨(pr Q).capacity aq sub hm i.property do' go o₁ t,
      (pr Q).capacity aq sub hm i.property do' go o₂ t⟩) ?_
  intro t ht
  obtain ⟨tx,mi,no|⟨mc,loss⟩⟩ := (mem_filter.mp ht).2
  · exact .inl (mem_filter.mpr ⟨mem_univ _,⟨tx,mi⟩,fun h => no h.2⟩)
  exact .inr (mem_filter.mpr ⟨mem_univ _,⟨tx,mi⟩,⟨tx,mc⟩,fun h => loss h.2⟩)

end
end V6.FailWalk
