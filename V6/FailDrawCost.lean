import V6.FailDrawAverage
import V6.FailDrawLabels

/-! Costs indexed by unrestricted ordered draws, evaluated immediately
before the relevant two sweeps. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}

variable [Fintype V]

def tableSum (P : Color V D) (x : V) (A : Finset (Fin D))
    (θ H : Color V D → ℝ) :=
  ∑ d, ∑ g ∈ Aᶜ, avg A fun i j =>
    let u := left A g d i
    let v := right A g d i j
    let C := Row.convert P x d u
    if u ≠ v then
      (if d ∈ A then 1 else 1+θ C) * H C * ((Late.lost C x g u v).card:ℝ)
    else 0

def rowSum (P : Color V D) (x : V) (A : Finset (Fin D))
    (θ : Color V D → ℝ) :=
  ∑ d, ∑ g, ∑ β ∈ Aᶜ, avg A fun i j =>
    let u := left A g d i
    let v := right A g d i j
    let C := Dispatch.post P x g d u v
    if u ≠ v then
      (if d ∈ A then 1 else 1+θ C) * ((Late.lost C x β v u).card:ℝ)
    else 0

def tableErr (P : Color V D) (x : V) (A : Finset (Fin D))
    (θ : Color V D → ℝ) :=
  ∑ d ∈ Aᶜ, ∑ _g ∈ Aᶜ, avg A fun i _ => 2*D*|θ P - θ (P.sweep x i d)|

def rowErr (P : Color V D) (x : V) (A : Finset (Fin D))
    (θ : Color V D → ℝ) :=
  ∑ d ∈ Aᶜ, ∑ g, ∑ _β ∈ Aᶜ, avg A fun i j =>
    2*|θ P - θ (Dispatch.post P x g d (left A g d i) (right A g d i j))|

def byLabel (A : Finset (Fin D)) (b : Bool → Fin D → Fin D → ℝ) (g d : Fin D) :=
  avg A fun i j =>
    let u := left A g d i
    let v := right A g d i j
    if u ≠ v then b (decide (d ∈ A)) u v else 0

end
end V6.FailDraw
