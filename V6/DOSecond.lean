import V6.DOFirst
import V6.DMixInject

/-! Second losses and surviving tests are counted in the same coloring,
after the two sweeps with fixed labels. No condition on membership in the
set of destinations is imposed in the image. -/
namespace V6.DCount.Outside
open Color Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D}
    {x y v t : V} {g d e i : Fin D} {j : ℕ} {W : Finset V}

def after (P : Color V D) (x : V) (g d i : Fin D) :=
  (P.sweep x i d).sweep x i g

omit [Fintype V] in
theorem after_missing (P : Color V D) (x : V) (g d i : Fin D) :
    (after P x g d i).missing x = P.missing x := by
  ext k
  simp only [after,mem_missing,sweep_at_x]

theorem second_target (h : P.Blank x y) (it : i ∈ P.missing x)
    (dx : d ∉ P.missing x) (gx : g ∉ P.missing x) (gd : g ≠ d)
    (tx : t ≠ x) (eg : P.edge v t g) (md : P.miss t d)
    (can : Can P x y v j {g,d,i}) (no : ¬hit P x v g d i) :
    t ∈ lost (after P x g d i) x g i ∪ secondary (after P x g d i) x g j i := by
  have first_off : ¬ P.link i d x t := by
    intro link
    exact no ⟨t,eg,record_of (mem_missing.mp it) (fun u => dx (mem_missing.mpr u)) tx link md⟩
  have gi : g ≠ i := by intro u; exact gx (u.symm ▸ it)
  have edge : (P.sweep x i d).edge v t g := (sweep_fixed gi gd).mpr eg
  have mi : (P.sweep x i d).miss t i := (off_path first_off).2.mpr md
  by_cases onpath : (P.sweep x i d).link i g x t
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,tx,sweep_link.mpr onpath,?_⟩
    rw [after,sweep_miss,if_neg (not_not.mpr onpath)]
    exact mi
  apply mem_union_right
  have edge' : (after P x g d i).edge v t i := by
    apply Color.symm
    rw [after,sweep_edge,if_pos onpath,Equiv.swap_apply_left]
    exact Color.symm _ edge
  have mg : (after P x g d i).miss t g := (off_path onpath).1.mpr mi
  have ch : Row.Off P (after P x g d i) x ({i,d} ∪ {i,g}) :=
    (Row.Off.sweep P x (K := {i,d}) (by simp) (by simp)).join
      (Row.Off.sweep _ x (K := {i,g}) (by simp) (by simp))
  have can' : Can P x y v j (insert i (insert g ({i,d} ∪ {i,g}))) := by
    rw [show insert i (insert g (({i,d}:Finset (Fin D)) ∪ {i,g})) = ({g,d,i} : Finset (Fin D))
      by ext a; simp only [mem_insert,mem_union,mem_singleton]; tauto]
    exact can
  have lb := (final_choice h ch can' tx edge' it mg gx).1
  rw [← off_missing ch] at lb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lb⟩,
    fun u => onpath (sweep_link.mp (record_spec u).2.1)⟩

theorem second_fixed (h : P.Blank x y) (it : i ∈ P.missing x)
    (dx : d ∉ P.missing x) (gx : g ∉ P.missing x) (gd : g ≠ d)
    (W : Finset V) (j : ℕ) :
    (rest P x y j W g d i).card ≤ residual (after P x g d i) x g i +
      (secondary (after P x g d i) x g j i).card := by
  let T := lost (after P x g d i) x g i ∪ secondary (after P x g d i) x g j i
  have lostBound : (lost (after P x g d i) x g i).card ≤ residual (after P x g d i) x g i :=
    lost_one (by rw [after_missing]; exact it) (by rw [after_missing]; exact gx)
  refine le_trans (b := T.card) ?_ ((card_union_le _ _).trans (Nat.add_le_add_right lostBound _))
  have ex (v) (hv : v ∈ rest P x y j W g d i) : ∃ t ∈ T, P.edge v t g := by
    obtain ⟨f,no⟩ := mem_filter.mp hv
    obtain ⟨⟨t,tx,eg,md⟩,can⟩ := (mem_filter.mp f).2
    exact ⟨t,second_target h it dx gx gd tx eg md can no,eg⟩
  apply card_le_card_of_injOn (fun v => if hv : v ∈ rest P x y j W g d i then (ex v hv).choose else v)
  · intro v hv
    rw [dif_pos hv]
    exact (ex v hv).choose_spec.1
  · intro v hv w hw eq
    change v ∈ rest P x y j W g d i at hv
    change w ∈ rest P x y j W g d i at hw
    simp only [dif_pos hv,dif_pos hw] at eq
    have a := (ex v hv).choose_spec.2
    rw [eq] at a
    exact P.det (P.symm a) (P.symm (ex w hw).choose_spec.2)

end
end V6.DCount.Outside
