import V6.Redirect
namespace V6.Color
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : ℕ} {P Q R : Color V D} {x y w t v u r s : V}
    {i j k c a b : Fin D} {S : Finset (Fin D)}


variable [Fintype V]

theorem Moves.smaller {T : Finset (Fin D)} (m : P.Moves x y w T) (sub : S ⊆ T) :
    P.Moves x y w S := by
  obtain ⟨Q,h,n,a⟩ := m
  exact ⟨Q,h,n,fun r s i hi => a r s i (sub hi)⟩

theorem cut_spare (h : P.miss x c) : (P.cut w t).miss x c :=
  fun ⟨s,g,_⟩ => h ⟨s,g⟩

theorem one_order (h : Blank P x y) (hd : ∀ z, P.deg x y z ≤ D)
    (ew : P.edge w t c) (ev : P.edge v u c) (wv : w ≠ v) (wu : w ≠ u)
    (xt : x ≠ t) (xu : x ≠ u) (mi : P.miss t i) (mj : P.miss u j)
    (xi : P.miss x i) (xj : P.miss x j) (xk : P.miss x k)
    (cc : ¬ P.miss x c) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (mw : P.Moves x y w {i,j,k,c}) (mv : P.Moves x y v {i,j,k,c})
    (path : (P.cut w t).link c k x v) : False := by
  let T : Finset (Fin D) := {j,k,c}
  have cj : c ≠ j := by rintro rfl; exact cc xj
  have ck : c ≠ k := by rintro rfl; exact cc xk
  have ic : i ≠ c := by rintro rfl; exact cc xi
  have hi : i ∉ T := by simp [T,ij,ik,ic]
  have sj : j ∈ T := by simp [T]
  have sk : k ∈ T := by simp [T]
  have sc : c ∈ T := by simp [T]
  have hm : ∀ l ∈ T, l ≠ c → P.miss x l := by
    intro l hl ne
    simp only [T,mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact xj
    · exact xk
    · exact (ne rfl).elim
  obtain ⟨Q,bq,hq⟩ := isolate h (hd w) mw xt.symm ew mi hi sc xi hm
  have eq : Q.edge v u c := (hq v u c sc).mpr ⟨ev,by
    rintro (⟨a,_⟩|⟨a,_⟩)
    · exact wv a.symm
    · exact wu a.symm⟩
  obtain ⟨R,hr,rc,rj,rw',rt,er,ur⟩ := redirect bq ck cj jk xt (adj_ne ⟨c,ew⟩)
    xu wu ((hq.miss sk).mpr (cut_spare xk)) ((hq.miss sj).mpr (cut_spare xj))
    ((hq.miss sc).mpr (cut_miss ew)) ((hq.miss sc).mpr (cut_miss_right ew))
    eq ((hq.miss sj).mpr (cut_spare mj)) (hq.symm.link sc sk path) sc sj sk
  obtain ⟨B,ha,hb,ab⟩ := mv.smaller (show T ⊆ {i,j,k,c} from subset_insert _ _)
  have xv : x ≠ v := by
    rintro eq
    have hh := (ha x v).mp (Or.inr (.inl ⟨rfl,rfl⟩))
    subst v
    rcases hh with ⟨_,a⟩|⟨_,g⟩|⟨_,g⟩
    · exact P.loop a
    · exact h.ne g
    · exact h.ne g
  have blank : Blank B x v :=
    ⟨xv,hb, fun C hC => h.block C (fun r s => (hC r s).trans (ha r s))⟩
  have dd : B.deg x v v = P.deg x y v := by
    unfold deg
    rw [show B.aug x v v = P.aug x y v from funext fun r => propext (ha v r)]
  exact close_move blank (dd.le.trans (hd v)) ((ab w t c sc).mp ew)
    (hr.trans (hq.support.trans ab.cut.support)) sc sj sk ck jk rc rj rw' rt er ur

/-- Lemma 7.2. Avoiding the four colors means every one of their color
classes stays fixed. This suffices even without bounding any other cost. -/
theorem two_moves (h : Blank P x y) (hd : ∀ z, P.deg x y z ≤ D)
    (ew : P.edge w t c) (ev : P.edge v u c) (distinct : ¬ (w = v ∧ t = u ∨ w = u ∧ t = v))
    (xt : x ≠ t) (xu : x ≠ u) (mi : P.miss t i) (mj : P.miss u j)
    (xi : P.miss x i) (xj : P.miss x j) (xk : P.miss x k)
    (cc : ¬ P.miss x c) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬ P.Moves x y w {i,j,k,c} ∨ ¬ P.Moves x y v {i,j,k,c} := by
  by_contra hno
  push_neg at hno
  have wv : w ≠ v := by rintro rfl; exact distinct (.inl ⟨rfl,P.det ew ev⟩)
  have wu : w ≠ u := by rintro rfl; exact distinct (.inr ⟨rfl,P.det ew (P.symm ev)⟩)
  have vt : v ≠ t := by rintro rfl; exact distinct (.inr ⟨P.det (P.symm ew) ev,rfl⟩)
  let T : Finset (Fin D) := {j,k,c}
  have ic : i ≠ c := by rintro rfl; exact cc xi
  have hi : i ∉ T := by simp [T,ij,ik,ic]
  have sk : k ∈ T := by simp [T]
  have sc : c ∈ T := by simp [T]
  have hm : ∀ l ∈ T, l ≠ c → P.miss x l := by
    intro l hl ne
    simp only [T,mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact xj
    · exact xk
    · exact (ne rfl).elim
  obtain ⟨Q,bq,hq⟩ := isolate h (hd w) hno.1 xt.symm ew mi hi sc xi hm
  have path : (P.cut w t).link c k x w := hq.link sc sk (link_flip.mp
    (bq.block.linked bq.ne bq.empty ((hq.miss sk).mpr (cut_spare xk))
      ((hq.miss sc).mpr (cut_miss ew))))
  rcases order_cut (v := v) (u := u) path with p|p
  · exact one_order h hd ew ev wv wu xt xu mi mj xi xj xk cc ij ik jk hno.1 hno.2 p
  · have eq : ({i,j,k,c} : Finset (Fin D)) = {j,i,k,c} := insert_comm _ _ _
    rw [eq] at hno
    exact one_order h hd ev ew wv.symm vt xu xt mj mi xj xi xk cc ij.symm jk ik hno.2 hno.1 p

end
end V6.Color
