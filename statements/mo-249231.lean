import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic

/-!
# Volume growth and visibility in hyperbolic spaces
Source: https://mathoverflow.net/questions/249231

The three families are presented in horospherical coordinates. The complex and quaternionic
constructors take the number of horizontal algebra coordinates, so their hyperbolic dimension
over the algebra is one more than that parameter. The octonionic constructor is the Cayley
hyperbolic plane. If the horizontal and central real dimensions are $m,k$, the two curvature
scales have rates $a,2a$. Thus $a=1$ gives the normalization with sectional curvatures in
$[-4,-1]$, and $a=1/2$ gives the normalization with sectional curvatures in $[-1,-1/4]$.
The radial polar density is $A\sinh(at)^{m+k}\cosh(at)^k$, where
$A=\operatorname{area}(S^{m+k})/a^{m+k}$ (see https://arxiv.org/abs/2401.00838,
Theorem 12.1 and its proof). Writing $k=2q+1$, the substitution $u=\sinh(at)$ gives
$(A/a)u^{m+k}(1+u^2)^q\,du$. Expanding the binomial and integrating the monomials
from zero gives exactly the finite sum in the definition of the ball volume.
We allow every $A>0$ because constant rescaling of the measure preserves the comparison.
Volume comparison is as $r$ tends to infinity.

The finite ideal points are pairs $(x,z)$ of horizontal and central coordinates. The
remaining ideal point is infinity. The coordinate tensor below is the imaginary part
of the product of a basis vector with the conjugate of another, using the usual
Cayley–Dickson basis. The alternating formula gives twice the imaginary product,
summed over the horizontal copies. This is the central correction in the Siegel model.

For the standard half-space distance formula, see equation (3.1) and the group law in
https://arxiv.org/abs/2210.02066. In the coordinates used here (the horizontal coordinates
in that distance formula are divided by two), let
$F(u,v)=(\|u\|^4+\|v\|^2)^{1/4}$ and
$W(x,z)=((1+\|x\|^2)^2+\|z\|^2)^{1/4}$.
At basepoint $(0,0,1)$, taking the height to zero in the distance formula gives
$\exp(-a(p\mid q))=F(x-y,w-z-B(x,y))/(W(p)W(q))$ for distinct finite ideal points,
and $1/W(p)$ for a finite point paired with infinity. The formula at infinity follows
by taking the height to infinity along the vertical line through the basepoint.
In these expressions the fourth root of a sum of two fourth powers is comparable
to their maximum, and $\sqrt{1+\|x\|^2}$ is comparable to $1+\|x\|$.
We also use the coordinate sup norms, which are equivalent to the Euclidean norms in
each of the two finite-dimensional spaces. Accordingly `boundaryKernel` is a uniformly
comparable coordinate expression, with
zero on the diagonal. For each positive $\varepsilon$, raising it to $\varepsilon/a$
preserves exactly the metric comparison asked in the question. Changing the basepoint
only changes the Gromov product by a bounded amount.

The growth base is $\exp(a(m+2k))$. The positive visual exponents run up to and
include $a$ in the presence of horizontal directions, and $2a$ in the
complex and quaternionic hyperbolic lines, which have constant curvature $-4a^2$.
-/

namespace OMA.S_mo_249231

open scoped BigOperators

inductive Space
  | complex (copies : ℕ)
  | quaternionic (copies : ℕ)
  | octonionic

def Space.copies : Space → ℕ
  | .complex n | .quaternionic n => n
  | .octonionic => 1

def Space.centralPairs : Space → ℕ
  | .complex _ => 0
  | .quaternionic _ => 1
  | .octonionic => 3

def Space.center (s : Space) : ℕ := 2 * s.centralPairs + 1

abbrev E (ι : Type) := ι → ℝ
abbrev HorizontalIndex (s : Space) := Fin s.copies × Fin (s.center + 1)
abbrev CenterIndex (s : Space) := Fin s.center
abbrev Coordinates (ι κ : Type) := E ι × E κ
abbrev Boundary (s : Space) := Option (Coordinates (HorizontalIndex s) (CenterIndex s))

def positiveOctonionCycle (i j l : ℕ) : Bool :=
  [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 4, 7),
    (1, 7, 6), (2, 5, 7), (3, 6, 5)].any fun (u, v, w) =>
      (i == u && j == v && l == w) ||
      (i == v && j == w && l == u) ||
      (i == w && j == u && l == v)

def imaginaryProduct (i j l : ℕ) : ℝ :=
  if j = 0 ∧ i = l then 1
  else if i = 0 ∧ j = l then -1
  else if positiveOctonionCycle j i l then 1
  else if positiveOctonionCycle i j l then -1
  else 0

noncomputable def tensor (s : Space) (i j : HorizontalIndex s) : E (CenterIndex s) :=
  fun l =>
    if i.1 = j.1 then imaginaryProduct i.2 j.2 (l.val + 1) else 0

noncomputable def bracket {ι κ : Type} [Fintype ι]
    (T : ι → ι → E κ) (x y : E ι) : E κ :=
  ∑ i, ∑ j, (x i * y j - x j * y i) • T i j

noncomputable def centralDifference {ι κ : Type} [Fintype ι]
    (T : ι → ι → E κ) (p q : Coordinates ι κ) : E κ :=
  q.2 - p.2 - bracket T p.1 q.1

noncomputable def heisenbergGauge {ι κ : Type} [Fintype ι] [Fintype κ]
    (T : ι → ι → E κ) (p q : Coordinates ι κ) : ℝ :=
  max ‖q.1 - p.1‖ (Real.sqrt ‖centralDifference T p q‖)

noncomputable def boundaryKernel {ι κ : Type} [Fintype ι] [Fintype κ]
    (T : ι → ι → E κ) : Option (Coordinates ι κ) → Option (Coordinates ι κ) → ℝ
  | some p, some q =>
      heisenbergGauge T p q / ((1 + heisenbergGauge T p 0) * (1 + heisenbergGauge T q 0))
  | some p, none | none, some p => 1 / (1 + heisenbergGauge T p 0)
  | none, none => 0

def radialDegree (m q j : ℕ) : ℕ := m + 2*q + 2*j + 2

noncomputable def ballVolume (m q : ℕ) (a A r : ℝ) : ℝ :=
  (A/a) * ∑ j ∈ Finset.range (q+1),
    ((q.choose j : ℕ) : ℝ) / (radialDegree m q j : ℝ) *
      Real.sinh (a*r) ^ radialDegree m q j

def ComparableOn {α : Type} (domain : Set α) (f g : α → ℝ) : Prop :=
  ∃ lower upper : ℝ, 0 < lower ∧ 0 < upper ∧
    ∀ x ∈ domain, lower * g x ≤ f x ∧ f x ≤ upper * g x

def HasGrowthBase (m q : ℕ) (a A base : ℝ) : Prop :=
  ∃ R ≥ (0 : ℝ), ComparableOn (Set.Ici R) (ballVolume m q a A) (fun r => base ^ r)

def IsVisualExponent (s : Space) (a ε : ℝ) : Prop :=
  ∃ d : MetricSpace (Boundary s),
    ComparableOn Set.univ (fun pq : Boundary s × Boundary s => @dist _ d.toDist pq.1 pq.2)
      (fun pq => boundaryKernel (tensor s) pq.1 pq.2 ^ (ε / a))

theorem main :
    ∀ (s : Space) (a : ℝ), 0 < a →
      (∀ A base : ℝ, 0 < A → 0 < base →
        (HasGrowthBase (s.copies * (s.center + 1)) s.centralPairs a A base ↔
          base = Real.exp (a * ((s.copies * (s.center + 1) + 2 * s.center : ℕ) : ℝ)))) ∧
      (∀ ε : ℝ, 0 < ε →
        (IsVisualExponent s a ε ↔ ε ≤ if s.copies = 0 then 2 * a else a)) := by sorry

end OMA.S_mo_249231
