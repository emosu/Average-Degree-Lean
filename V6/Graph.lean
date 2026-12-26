import V6.Fan
import V6.Sweep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace V6
open Finset
open scoped Classical
noncomputable section

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loop : ∀ {u}, ¬ adj u u

namespace Graph
variable {V : Type} {D : ℕ} {G : Graph V} {x y : V}

def Colorable (G : Graph V) (D : ℕ) : Prop :=
  ∃ P : Color V D, ∀ u v, P.adj u v ↔ G.adj u v

/-- A graph on W is represented on V by isolating every vertex outside W.
Vertices outside W impose no constraints on edge colors. -/
structure ProperSub (G : Graph V) (W : Set V) (H : Graph V) : Prop where
  edges : ∀ {u v}, H.adj u v → G.adj u v
  ends : ∀ {u v}, H.adj u v → u ∈ W ∧ v ∈ W
  strict : (∃ u, u ∉ W) ∨ ∃ u v, G.adj u v ∧ ¬ H.adj u v

def erase (G : Graph V) (x y : V) : Graph V where
  adj u v := G.adj u v ∧ ¬ (u = x ∧ v = y ∨ v = x ∧ u = y)
  symm h := ⟨G.symm h.1, fun a => h.2 a.symm⟩
  loop h := G.loop h.1

variable [Fintype V]

def N (G : Graph V) (x : V) := univ.filter (G.adj x)
@[simp] theorem mem_N : y ∈ G.N x ↔ G.adj x y := by simp [N]
def deg (G : Graph V) (x : V) := (G.N x).card
def p (G : Graph V) (D : ℕ) (x : V) := D - G.deg x
def ball1 (G : Graph V) (U : Finset V) := U ∪ U.biUnion G.N
def ball2 (G : Graph V) (U : Finset V) := G.ball1 (G.ball1 U)

/-- Maximum degree D, chromatic index D+1, and all proper subgraphs D-colorable.
A coloring using fewer colors is automatically one with a larger palette. -/
structure Critical (G : Graph V) (D : ℕ) : Prop where
  cap : ∀ v, G.deg v ≤ D
  attained : ∃ v, G.deg v = D
  upper : G.Colorable (D+1)
  lower : ¬ G.Colorable D
  minimal : ∀ W H, G.ProperSub W H → H.Colorable D

theorem Critical.neighbor (h : G.Critical D) (x : V) : ∃ y, G.adj x y := by
  by_contra hn
  refine h.lower (h.minimal {u | u ≠ x} G ⟨fun e => e, ?_,.inl ⟨x,fun t => t rfl⟩⟩)
  intro u v e
  exact ⟨fun eq => hn ⟨v,eq ▸ e⟩, fun eq => hn ⟨u,eq ▸ G.symm e⟩⟩

theorem Critical.blank (h : G.Critical D) (e : G.adj x y) :
    ∃ P : Color V D, P.Blank x y ∧ (∀ u v, P.aug x y u v ↔ G.adj u v) ∧
      ∀ v, P.deg x y v = G.deg v := by
  have he : G.ProperSub Set.univ (G.erase x y) :=
    ⟨fun ha => ha.1, fun _ => ⟨trivial,trivial⟩,
      .inr ⟨x,y,e,fun t => t.2 (.inl ⟨rfl,rfl⟩)⟩⟩
  obtain ⟨P,hp⟩ := h.minimal _ _ he
  have ha (u v) : P.aug x y u v ↔ G.adj u v := by
    rw [Color.aug, hp]
    constructor
    · rintro (a|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact a.1
      · exact e
      · exact G.symm e
    · intro a
      by_cases b : u = x ∧ v = y ∨ v = x ∧ u = y
      · exact .inr b
      · exact .inl ⟨a,b⟩
  refine ⟨P,⟨fun eq => G.loop (eq ▸ e),fun a => ((hp x y).mp a).2 (.inl ⟨rfl,rfl⟩),?_⟩,ha,?_⟩
  · exact fun Q hQ => h.lower ⟨Q,fun u v => (hQ u v).trans (ha u v)⟩
  · intro v
    unfold Color.deg deg N
    rw [show P.aug x y v = G.adj v by exact funext fun w => propext (ha v w)]

theorem Critical.val (h : G.Critical D) (e : G.adj x y) :
    G.p D x + 1 ≤ ((G.N y).filter (fun v => v ≠ x ∧ G.deg v = D)).card := by
  obtain ⟨P,b,ha,hd⟩ := h.blank e
  have t := Color.adjacency b.block b.ne b.empty (fun v => (hd v).le.trans (h.cap v))
  simpa only [Color.fullOthers,p,N,hd,ha,filter_filter] using t

end Graph
end
end V6
