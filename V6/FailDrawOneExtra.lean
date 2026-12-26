import V6.FailDrawSuccess

/-! Test a selected edge even when its preparation may succeed. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}
variable [Fintype V] {wit : V → Finset (Fin D)}


theorem Eligible.one (a₀ : Eligible P x y e l wit d t p) :
    ∃ S : Finset (Fin D), S.card ≤ 17 ∧ ∀ i ∈ P.missing x, ∀ j ∈ (P.missing x).erase i,
      1 ≤ firstPrice P x t d i + stagePrice P x y e l d t p i j + rowPrice P x d t p i j +
        restorePrice P x y e l wit d t p i j + (bar S i+bar S j) := by
  by_cases ok : Allowed P x y e l d t p
  · obtain ⟨S,ss,h⟩ := ok.one
    exact ⟨S,ss,fun i hi j hj => (h i hi j hj).trans
      (add_le_add (le_add_of_nonneg_right (ite_nonneg zero_le_one le_rfl)) le_rfl)⟩
  obtain ⟨a,β,g,yz,zw,term,mt,bf,df,db,sz⟩ := a₀.resolve_left ok
  let T := insert β (excluded P x a e false (wit p.1))
  have ts : T.card ≤ 15 := by
    simp only [T,excluded,Bool.false_eq_true,if_false,Finset.union_empty]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (by omega))))))
  have gb : g ≠ β := by
    rintro rfl
    exact term.zt (P.det (P.symm zw) term.edge)
  have tg : g ∉ T := by simp only [T,mem_insert,not_or]; exact ⟨gb,term.free⟩
  have td : d ∉ T := by simp only [T,mem_insert,not_or]; exact ⟨db,df⟩
  let S := insert g (insert d T)
  have sc : S.card ≤ 17 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ ts)))
  refine ⟨S,sc,?_⟩
  intro i hi j hj
  have f : 0 ≤ firstPrice P x t d i := ite_nonneg zero_le_one le_rfl
  have b := stagePrice_nn P x y e l d t p i j
  have c := rowPrice_nn P x d t p i j
  have r : 0 ≤ restorePrice P x y e l wit d t p i j := ite_nonneg zero_le_one le_rfl
  have bi : 0 ≤ bar S i := ite_nonneg zero_le_one le_rfl
  have bj : 0 ≤ bar S j := ite_nonneg zero_le_one le_rfl
  by_cases si : i ∈ S
  · have q : bar S i = 1 := if_pos si
    linarith only [q,bj,f,b,c,r]
  by_cases sj : j ∈ S
  · have q : bar S j = 1 := if_pos sj
    linarith only [q,bi,f,b,c,r]
  simp only [S,mem_insert,not_or] at si sj
  have gd : g ≠ d := fun h => mt ⟨_,h ▸ P.symm term.edge⟩
  have draw := valid rfl gd hi hj si.1 si.2.1
  have dj := avoids tg td si.2.2 sj.2.2 (P.missing x)
  let m := left (P.missing x) g d i
  let n := right (P.missing x) g d i j
  by_cases pay : FirstLoss P x t g d m n ∨ TableLoss P x y p.1 p.2 t e g d m n l ∨
      RowLoss P x p.1 p.2 t β g d m n
  · rcases pay with ⟨do',hit⟩|mid|last
    · unfold m n at hit
      rw [outside_first do'] at hit
      have v : firstPrice P x t d i = 1 := if_pos ⟨do',hit⟩
      linarith only [v,b,c,r,bi,bj]
    · have v : 1 ≤ stagePrice P x y e l d t p i j := by
        unfold stagePrice
        refine le_trans ?_ (single_le_sum (fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_univ g))
        rw [if_pos ⟨mid,draw.distinct.symm⟩]
      linarith only [v,f,c,r,bi,bj]
    · have v : 1 ≤ rowPrice P x d t p i j := by
        unfold rowPrice
        refine le_trans ?_ (single_le_sum (fun _ _ =>
          sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_univ g))
        refine le_trans ?_ (single_le_sum (fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_univ β))
        rw [if_pos ⟨term.xt.symm,last,draw.distinct.symm⟩]
      linarith only [v,f,b,r,bi,bj]
  have v : restorePrice P x y e l wit d t p i j = 1 :=
    if_pos ⟨ok,a,β,g,yz,zw,term,mt,bf,df,db,draw,dj,pay⟩
  linarith only [v,f,b,c,bi,bj]

theorem Eligible.average (a : Eligible P x y e l wit d t p) (ha : A = P.missing x)
    (hk : 2 ≤ A.card) :
    1 ≤ freq (P.pathRecord x A d) t + price P x y e l A d t p +
      avg A (restorePrice P x y e l wit d t p) + 34/A.card := by
  obtain ⟨S,ss,u⟩ := a.one
  subst A
  have h := avg_mono (f:=fun _ _ => 1) hk u
  rw [avg_const hk, avg_add _ _ (fun i j => bar S i+bar S j),
    avg_add _ _ (restorePrice P x y e l wit d t p),
    avg_add _ _ (rowPrice P x d t p),avg_add _ (fun i _ => firstPrice P x t d i)
      (stagePrice P x y e l d t p), first_avg rfl hk] at h
  have r := (avg_bar hk S).trans (div_le_div_of_nonneg_right
    (show 2*(S.card:ℝ) ≤ 34 by exact_mod_cast (show 2*S.card ≤ 34 by omega))
    (Nat.cast_nonneg _))
  unfold price
  linarith only [h,r]

end
end V6.FailDraw
