import V6.FailCoverCommon
import V6.FailCoverFour

/-! Combine six rounds of double counting with the conflict-free
selection of four actual paths. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

namespace Data
variable (q : Data G P x y e fixed R l)

variable {A : Finset (Fin D)} {E : Finset (V × V)}
  {Accept : V × V → Fin D → Fin D → Prop} {ε : ℝ}

structure CommonPaths (q : Data G P x y e fixed R l) (z : V) (E : Finset (V × V))
    (A : Finset (Fin D)) (Accept : V × V → Fin D → Fin D → Prop)
    (δ i : Fin 6 → Fin D) (a : Fin 4 → V × V) : Prop where
  inj : Function.Injective a
  mem : ∀ j, a j ∈ E
  common : Common A Accept (univ.image a) δ i
  avoids : ∀ j, Disjoint (q.colors z (a j)) (list δ i)
  disj : ∀ j k, j ≠ k → Disjoint (q.colors z (a j)) (q.colors z (a k))
  stops : ∀ j k, (a j).2 ≠ (a k).1
  sites : ∀ j k, j ≠ k → Arms.Sites x y z (a j).1 (a k).1 (a j).2 (a k).2

omit [Fintype V] in
theorem CommonPaths.accept {δ i : Fin 6 → Fin D} {a : Fin 4 → V × V}
    (u : q.CommonPaths z E A Accept δ i a) (j : Fin 4) (k : Fin 6) :
    Accept (a j) (δ k) (i k) :=
  u.common.accept _ (mem_image_of_mem _ (mem_univ j)) k

theorem common_four (hz : z ∈ q.S) (sub : E ⊆ q.paths z) (pack : q.packed z E)
    (hp : 0 < ε) (hk : 42 ≤ ε*A.card)
    (dense : ∀ p ∈ E, ε*D*A.card ≤ ((pairs A Accept p).card:ℝ))
    (many : 24 ≤ (ε/2)^6*E.card) :
    ∃ δ i a, q.CommonPaths z E A Accept δ i a := by
  have pos : E.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,card_empty,Nat.cast_zero,mul_zero] at many
    norm_num at many
  obtain ⟨F,fs,δ,i,ok,n⟩ := common_six hp hk pos dense
  have size : 24 ≤ F.card := by exact_mod_cast many.trans n
  have sz : (list δ i).card + 12 ≤ F.card := by
    have := list_size δ i
    omega
  have pf : q.packed z F := fun p a w b => pack p (fs a) w (fs b)
  obtain ⟨a,inj,mem,avoid,stop,sites⟩ := q.four_paths hz (fs.trans sub) pf _ sz
  refine ⟨δ,i,a,inj,fun j => fs (mem j),?_,avoid,
    fun _ _ ne => q.four_disjoint pf inj mem ne,stop,sites⟩
  refine ⟨ok.inside,ok.left,ok.right,ok.cross,?_⟩
  intro p pm
  obtain ⟨j,_,rfl⟩ := mem_image.mp pm
  exact ok.accept _ (mem j)

theorem no_common_bound (hz : z ∈ q.S) (sub : E ⊆ q.paths z)
    (hp : 0 < ε) (hk : 42 ≤ ε*A.card)
    (dense : ∀ p ∈ E, ε*D*A.card ≤ ((pairs A Accept p).card:ℝ))
    (no : ∀ δ i a, ¬ q.CommonPaths z E A Accept δ i a) :
    q.bounded z E ⌈24/(ε/2)^6⌉₊ := by
  intro F fs pack
  have lt : (ε/2)^6*F.card < 24 := by
    by_contra! many
    obtain ⟨δ,i,a,u⟩ := q.common_four hz (fs.trans sub) pack hp hk
      (fun p m => dense p (fs m)) many
    exact no δ i a ⟨u.inj,fun j => fs (u.mem j),u.common,u.avoids,u.disj,u.stops,u.sites⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  exact (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).le.trans lt.le)

end Data
end
end V6.FailCover
