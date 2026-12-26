import V6.JointSupply
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}
variable {δ : Fin D} {C H : Finset (Fin D)} {l n r b N : ℕ}

/-- The admissible counted labels on a regular edge, after the omissions.
The last set C is the previous set of edge colors. -/
def counts (P : Color V D) (x t : V) (e : Fin D) (R : Finset (Fin D))
    (fixed : Bool) (H C : Finset (Fin D)) :=
  (P.missing t).filter fun d => d ≠ e ∧ d ∉ H ∧
    (fixed = true → d ∉ P.missing x) ∧
    (d ∈ P.missing x ∨ eligible P x t d R ∨ d ∈ C)

variable {X : Finset V} {d : Fin D} {M : ℕ}

def nextColors (P : Color V D) (x y : V) (e : Fin D) (X : Finset V)
    (I R : Finset (Fin D)) (fixed : Bool) (l M : ℕ) (C : Finset (Fin D)) :=
  univ.filter fun c => ∃ v ∈ X, ∃ t, t ≠ x ∧ P.edge v t c ∧
    ∃ H, Allowed P x y v fixed I l H ∧ c ∉ H ∧ M < (counts P x t e R fixed H C).card

def layer (P : Color V D) (x y : V) (e : Fin D) (X : Finset V)
    (I R : Finset (Fin D)) (fixed : Bool) (l M : ℕ) : ℕ → Finset (Fin D)
  | 0 => ∅
  | j+1 => nextColors P x y e X I R fixed l M (layer P x y e X I R fixed l M j)

theorem counts_mono {C' : Finset (Fin D)} (le : C ⊆ C') :
    counts P x t e R fixed H C ⊆ counts P x t e R fixed H C' := by
  intro d hd
  obtain ⟨m,ne,h,out,u⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨m,ne,h,out,u.imp_right (fun f => f.imp_right fun g => le g)⟩

theorem layer_step (P : Color V D) (x y : V) (e : Fin D) (X : Finset V)
    (I R : Finset (Fin D)) (fixed : Bool) (l M j : ℕ) :
    layer P x y e X I R fixed l M j ⊆ layer P x y e X I R fixed l M (j+1) := by
  induction j with
  | zero => rw [layer]; exact empty_subset _
  | succ j ih =>
    rw [layer,layer]
    intro c hc
    obtain ⟨v,hv,t,tx,vt,H,m,free,sz⟩ := (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨mem_univ _,v,hv,t,tx,vt,H,m,free,sz.trans_le
      (card_le_card (counts_mono ih))⟩

theorem count_not_y (blank : P.Blank x y) (sub : R ⊆ P.missing x)
    (seen : ∀ c ∈ C, P.sees y c) (hd : d ∈ counts P x t e R fixed H C) : t ≠ y := by
  rintro rfl
  obtain ⟨m,_,_,_,u⟩ := mem_filter.mp hd
  have md := mem_missing.mp m
  rcases u with hx|el|dc
  · exact blank.block.disj blank.ne blank.empty (mem_missing.mp hx) md
  · exact ineligible_at_y blank md sub el
  · exact md (seen d dc)

theorem counted_many (a : Room P x I R fixed l b r n)
    (sup : ∀ c ∈ C, Supply P x y c R fixed j n r) (tx : t ≠ x)
    (hd : d ∈ counts P x t e R fixed H C) :
    Many R (targets P x t d R fixed j n) fixed r := by
  obtain ⟨m,_,_,out,u⟩ := mem_filter.mp hd
  have md := mem_missing.mp m
  by_cases dc : d ∈ C
  · exact (sup d dc).offers t md
  have q : d ∈ P.missing x ∨ eligible P x t d R := by tauto
  cases fixed
  · obtain ⟨rfl,sz⟩ := a.large rfl
    have h := a.pos
    have hi : 2 ≤ (P.missing x).card := by nlinarith
    have offers := large_offers tx md hi q j n
    exact offers.le.trans (Nat.mul_le_mul_right _ h)
  · exact fixed_offers tx md (out rfl) a.sub (a.fixed_size rfl).2
      (q.resolve_left (out rfl)) j n


end
end V6.Joint
