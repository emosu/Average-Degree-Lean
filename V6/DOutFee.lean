import V6.DOuter
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sum

/-! Transfer ordered pairs to counted triples. For the long rule a
single witnessing palette excludes at most eight inside labels. For
the short rule the excluded triples go directly to the exception set. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y v : V} {e g c i : Fin D}
    {a j d : ℕ} {W : Finset V}

namespace Draw
abbrev Source (V : Type) (D : ℕ) := Σ _ : V, Σ _ : Fin D × Fin D, Fin D
abbrev Target (V : Type) (D : ℕ) :=
  (Σ _ : Fin D, Σ _ : Fin D, Σ _ : Fin D, V) ⊕
  (Σ _ : V, Fin D × Fin D × Fin D)

def draw (P : Color V D) (x y v : V) (j a : ℕ) (p : Fin D × Fin D) :=
  (P.missing x).filter fun i => a = 0 ∨ Can P x y v j {p.1,p.2,i}

def source (P : Color V D) (x y : V) (e : Fin D) (j a : ℕ) (W : Finset V) :
    Finset (Source V D) :=
  W.sigma fun v => (outer P x y v e j).sigma (draw P x y v j a)

def target (P : Color V D) (x y : V) (e : Fin D) (j a : ℕ) (W : Finset V) :
    Finset (Target V D) :=
  ((P.outside x e).sigma fun g => ((P.outside x e).erase g).sigma fun c =>
    (P.missing x).sigma fun i => triples P x y j W g c i).disjSum
  (W.sigma fun v => if a = 0 then except3 P x y v e else ∅)

def code (P : Color V D) (x y : V) (j : ℕ) : Source V D → Target V D
  | ⟨v,⟨(g,c),i⟩⟩ => if Can P x y v j {g,c,i} then .inl ⟨g,⟨c,⟨i,v⟩⟩⟩ else .inr ⟨v,(g,c,i)⟩

def recover : Target V D → Source V D
  | .inl ⟨g,⟨c,⟨i,v⟩⟩⟩ => ⟨v,⟨(g,c),i⟩⟩
  | .inr ⟨v,(g,c,i)⟩ => ⟨v,⟨(g,c),i⟩⟩

theorem many {p : Fin D × Fin D} (ha : a = 0 ∨ a = j) (h : p ∈ outer P x y v e j) :
    (P.missing x).card - a ≤ (draw P x y v j a p).card := by
  rcases ha with rfl | rfl
  · simp [draw]
  obtain ⟨adj,K,dj,sz,mv⟩ := (mem_filter.mp h).2.2.2.1
  have sub : P.missing x \ K ⊆ draw P x y v a a p := by
    intro i hi
    obtain ⟨inside,out⟩ := mem_sdiff.mp hi
    refine mem_filter.mpr ⟨inside,.inr ⟨adj,K,?_,sz,mv⟩⟩
    apply disjoint_right.mpr
    intro b hb
    rcases mem_insert.mp hb with eq|hb
    · exact disjoint_right.mp dj (mem_insert.mpr (.inl eq))
    rcases mem_insert.mp hb with eq|hb
    · exact disjoint_right.mp dj (mem_insert_of_mem (mem_singleton.mpr eq))
    exact (mem_singleton.mp hb).symm ▸ out
  have eq := card_sdiff_add_card_inter (P.missing x) K
  rw [inter_comm] at eq
  have le := card_le_card sub
  omega

theorem inject (h : a = 0 → j = 1) :
    (source P x y e j a W).card ≤ (target P x y e j a W).card := by
  have back : Function.LeftInverse recover (code P x y j) := by
    rintro ⟨v,⟨⟨g,c⟩,i⟩⟩
    simp only [code]
    split <;> rfl
  apply card_le_card_of_injOn (code P x y j) _ back.injective.injOn
  rintro ⟨v,⟨⟨g,c⟩,i⟩⟩ hu
  simp only [source,mem_sigma,outer,mem_filter,mem_product,draw] at hu
  obtain ⟨hv,⟨⟨hg,hc⟩,ne,tr,_,el⟩,hi,go⟩ := hu
  by_cases can : Can P x y v j {g,c,i}
  · simp only [code,target,if_pos can,inl_mem_disjSum,mem_sigma,mem_erase,triples,mem_filter]
    exact ⟨hg,⟨ne.symm,hc⟩,hi,hv,tr,can⟩
  · have az := go.resolve_right can
    have one := h az
    subst j
    simp only [code,target,if_neg can,inr_mem_disjSum,mem_sigma,if_pos az,except3,mem_filter]
    exact ⟨hv,mem_univ _,el,hg,hc,hi,can⟩

end Draw

open Draw

theorem outer_fee (P : Color V D) (x y : V) (e : Fin D) (j a d : ℕ) (W : Finset V)
    (h : (a=8 ∧ d=0 ∧ j=8) ∨ (a=0 ∧ j=1 ∧ ∀ v ∈ W, (except3 P x y v e).card ≤ d)) :
    ((P.missing x).card-a)*(∑ v ∈ W, (outer P x y v e j).card) ≤
    (∑ g ∈ P.outside x e, ∑ c ∈ (P.outside x e).erase g, ∑ i ∈ P.missing x,
      (triples P x y j W g c i).card) + W.card*d := by
  have ha : a = 0 ∨ a = j := by rcases h with ⟨u,_,w⟩|⟨u,_⟩ <;> omega
  have h₁ : a = 0 → j = 1 := by rcases h with ⟨u,_,_⟩|⟨_,u,_⟩ <;> omega
  refine le_trans (b := (source P x y e j a W).card) ?_ ((inject h₁).trans ?_)
  · rw [source,card_sigma,mul_sum]
    apply sum_le_sum
    intro v _
    rw [card_sigma,Nat.mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun p hp => many ha hp)
  · rw [target,card_disjSum,card_sigma,card_sigma]
    simp_rw [card_sigma]
    apply Nat.add_le_add_left
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v hv
    rcases h with ⟨u,_,_⟩|⟨u,_,h⟩
    · simp [u]
    · rw [if_pos u]
      exact h v hv

end
end V6.DCount
