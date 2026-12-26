import V6.Lemma43
import V6.Lemma35
import V6.Lemma42
import V6.Global
import V6.Mixed
namespace V6.Uni
open Color Graph Graph.Chain Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z t w : V}

structure Data (G : Graph V) (D : ℕ) where
  π : V → V → Color V D
  η : V → V → Fin D
  frame : ∀ x y, y ∈ G.N x → Frame G (π x y) x y
  miss : ∀ x y, y ∈ G.N x → (π x y).miss y (η x y)

def s (G : Graph V) (D : ℕ) (x : V) := (G.deg x:ℝ)/D

def roots (G : Graph V) (D : ℕ) (U : Finset V) := U.filter fun x => 12 ≤ G.p D x
def lows (G : Graph V) (D : ℕ) (U : Finset V) := U.filter fun x => 3*G.deg x < D

def Y (G : Graph V) (U : Finset V) (z : V) : ℝ := if z ∈ G.ball2 U then 7/4 else 0
def W (G : Graph V) (D : ℕ) (U : Finset V) (z : V) : ℝ :=
  if z ∈ G.ball2 U then Uniform.W (if z ∈ U then G.p D z else 0) else 0
def L (G : Graph V) (D : ℕ) (U : Finset V) (t : V) : ℝ :=
  if t ∈ U then Uniform.ell D (G.p D t) else 0
def b (G : Graph V) (D : ℕ) (U : Finset V) (t : V) : ℝ :=
  if t ∈ U then Uniform.bWeight (G.p D t) else 0
def J (G : Graph V) (D : ℕ) (U : Finset V) := T2 G D (L G D U)

def bonus (G : Graph V) (D : ℕ) (x : V) :=
  max ((D:ℝ)-3*(G.deg x:ℝ)) 0*(1-s G D x)

def energy (Y M : V → ℝ) := ∑ z, (2 * Y z * M z - (M z)^2)
def av (G : Graph V) (x : V) (a : V → ℝ) := (∑ y ∈ G.N x, a y)/(G.deg x:ℝ)
def q (r : Data G D) (x y : V) := destRate (r.π x y) x y (r.η x y)
def gainY (r : Data G D) (n : V → ℕ) (x : V) :=
  Uniform.bm (G.p D x) (s G D x) + Uniform.ell D (G.p D x) *
    av G x (fun y => Uniform.Pw D (G.p D x) (n x) (s G D x) (q r x y))
def gainW (r : Data G D) (x : V) :=
  let m := G.p D x
  let a := s G D x
  Uniform.ell D m * av G x (fun y => Uniform.Q m a (1/(m:ℝ)) (q r x y)
    (Uniform.cap a) (Uniform.T₂ (m-1)))


end
end V6.Uni
