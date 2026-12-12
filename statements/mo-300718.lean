import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Cotton–York orthogonality and integrability of the Ricci eigenplanes

Source https://mathoverflow.net/questions/300718
Question by debabrata chakraborty. Argument and formalization by @siddsg7.

We give a necessary and sufficient geometric condition, and a compact
example with three distinct Ricci eigenvalues, no integrable eigenplane
and nonzero Cotton–York tensor. The condition is local on the open dense
set of constant eigenvalue multiplicities.

Use an oriented orthonormal Ricci frame e₀,e₁,e₂ on this set. Write
rᵢ for the eigenvalues, Γᵢⱼₖ for the connection coefficients and
tᵢ = ⟨[eⱼ,eₖ],eᵢ⟩ for cyclic (i,j,k). By Frobenius, the vanishing
of tᵢ on a neighborhood means integrability of the plane normal to
eᵢ. The criterion is a weighted sum of these obstructions. When two
eigenvalues agree it reduces to integrability of the repeated plane.
In a scalar region it holds automatically.

Here are the geometric inputs to the frame formulation. The ordered
Ricci eigenvalues are continuous and local smooth orthonormal eigenframes
exist where their multiplicities are locally constant. The coefficients
Γ are skew in their last two slots. Torsion freeness gives the bracket
in the definition of twist. For distinct j,k the Schouten component
Pⱼₖ vanishes identically in the frame, so its covariant derivative
has just the two connection terms below. We take the curl of P to get
the Cotton–York tensor. Only its diagonal contributes to the contraction
against Ricci. The absolute contraction W is continuous even without a
global choice of orientation. The frame data off the regular locus are
unused. These facts leave a purely tensorial and topological criterion.

The compact example uses the standard model Γ₀∖PSL₂(ℝ), the unit tangent
bundle of a closed oriented hyperbolic surface. The external background
is existence of such a surface and this identification. A left-invariant
frame descends along the left quotient. Take a reference basis with
cyclic bracket coefficients (1,1,-1), for example half the matrices
diag(1,-1), [[0,1],[1,0]], [[0,-1],[1,0]] in that order. Rescale each
basis field by a positive number and declare them orthonormal. We verify
the bracket rescaling, the Levi-Civita connection by the Koszul formula,
the Ricci components by the constant-frame curvature formula, and all
the stated properties for a suitable parameter.
-/

namespace OMA.S_mo_300718

open Set

abbrev Triple := Fin 3 → ℝ
abbrev Coeff := Fin 3 → Fin 3 → Fin 3 → ℝ

def Skew (G : Coeff) : Prop := ∀ i j k, G i j k = -G i k j

noncomputable section

def sch (r : Triple) (i : Fin 3) := r i - (r 0+r 1+r 2)/4

def off (r : Triple) (G : Coeff) (i j k : Fin 3) :=
  -(G i j k) * sch r k - G i k j * sch r j

def cotton (r : Triple) (G : Coeff) : Triple :=
  ![off r G 1 2 0 - off r G 2 1 0,
    off r G 2 0 1 - off r G 0 2 1,
    off r G 0 1 2 - off r G 1 0 2]

def contraction (r : Triple) (G : Coeff) := ∑ i, r i * cotton r G i

def twist (G : Coeff) : Triple :=
  ![G 1 2 0 - G 2 1 0, G 2 0 1 - G 0 2 1, G 0 1 2 - G 1 0 2]

def obstruction (r t : Triple) :=
  (r 0-r 1)*(r 0-r 2)*t 0 + (r 1-r 2)*(r 1-r 0)*t 1 +
    (r 2-r 0)*(r 2-r 1)*t 2

def regular {X : Type} [TopologicalSpace X] (r : X → Triple) : Set X :=
  ⋂ i, ⋂ j, (frontier {p | r p i = r p j})ᶜ

def Criterion : Prop :=
  (∀ (r : Triple) (G : Coeff), Skew G →
    contraction r G = -obstruction r (twist G)) ∧
  (∀ (r : Triple) (G : Coeff), Skew G → r 1 = r 2 → r 0 ≠ r 1 →
    (contraction r G = 0 ↔ twist G 0 = 0)) ∧
  ∀ (X : Type) [TopologicalSpace X] [BaireSpace X]
    (r : X → Triple) (G : X → Coeff) (W : X → ℝ),
    (∀ i, Continuous fun p => r p i) → Continuous W →
    (∀ p ∈ regular r, Skew (G p) ∧ W p = |contraction (r p) (G p)|) →
    Dense (regular r) ∧ ((∀ p, W p = 0) ↔
      ∀ p ∈ regular r, obstruction (r p) (twist (G p)) = 0)

def bracket (t : Triple) : Coeff := fun i j k =>
  ![![0, t 2, -t 1], ![-t 2, 0, t 0], ![t 1, -t 0, 0]] i j *
    (if i ≠ k ∧ j ≠ k then 1 else 0)

def koszul (b : Coeff) : Coeff := fun i j k => (b i j k - b j k i + b k i j)/2

def ricci (b G : Coeff) (i j : Fin 3) :=
  ∑ k, ∑ l, (G i j l * G k l k - G k j l * G i l k - b k i l * G l j k)

def ExampleMetric : Prop :=
  ∃ (c : ℝ) (s r : Triple), -2 < c ∧ c < -1 ∧
    (∀ i, 0 < s i) ∧
    let b := bracket ![1, 2, c]
    let G := koszul b
    (∀ i j k, b i j k = s i * s j / s k * bracket ![1, 1, -1] i j k) ∧
    Skew G ∧ (∀ i j, ricci b G i j = if i = j then r i else 0) ∧
    r 0 < r 1 ∧ r 1 < r 2 ∧ (∀ i, twist G i ≠ 0) ∧
    0 < cotton r G 2 ∧ contraction r G = 0

def Claim : Prop := Criterion ∧ ExampleMetric

end

theorem main : Claim := by
  sorry

end OMA.S_mo_300718
