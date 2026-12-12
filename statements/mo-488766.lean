import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Computing the sphere integral with an interior and an exterior pole
Source: Changwei Xiong, https://mathoverflow.net/questions/488766
Series and proof by @siddsg7.

We answer the request for an explicit expression for the whole function F
by an absolutely convergent series of finite elementary expressions. The
truncation error decreases geometrically in the refinement level for each
fixed pair of poles. Level n uses 4^n evaluations and its error is at most
errorConstant x y / 2^n. The constant is explicit and can be conservative
when a pole approaches the sphere. No elementary closed form is asserted.

Coordinates are Cartesian triples, using the Euclidean dot product and
squared radius. Unnormalized surface measure on the unit sphere is written
in standard spherical coordinates colatitude πu and longitude 2πv, including
the Jacobian. We use the question's second expression for G, which extends
across the polar directions. The separate one-dimensional auxiliary integral
introduced in the edit is unnecessary for this evaluation.
-/

namespace OMA.S_mo_488766
noncomputable section
open Real Finset

abbrev Point := ℝ × ℝ × ℝ

def dot (x z : Point) := x.1*z.1 + x.2.1*z.2.1 + x.2.2*z.2.2

def sqDist (x z : Point) := dot x x + dot z z - 2 * dot x z

def sphere (p : ℝ × ℝ) : Point :=
  (sin (π*p.1) * cos (2*π*p.2), sin (π*p.1) * sin (2*π*p.2), cos (π*p.1))

def integrand (x y : Point) (p : ℝ × ℝ) : ℝ :=
  let z := sphere p
  let r := Real.sqrt (sqDist x z)
  2 * π^2 * sin (π*p.1) * (1 - (dot y y - 1)^2 / sqDist y z ^ 2) *
    (2/r - Real.log (r - dot x z + 1))

def surface (x y : Point) :=
  ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, integrand x y (u,v)

def average (N : ℕ) (f : ℝ → ℝ) :=
  ∑ i ∈ range N, f ((i:ℝ) / N) * (N:ℝ)⁻¹

def grid (x y : Point) (n : ℕ) :=
  average (2^n) fun u => average (2^n) fun v => integrand x y (u,v)

/-- With Gₙ the finite grid average, the series terms are Gₙ₊₁ − Gₙ.
G₀ vanishes because the area factor is zero at the north pole. -/
def block (x y : Point) (n : ℕ) := grid x y (n+1) - grid x y n

/-- Absolute value and Lipschitz bounds, respectively. -/
structure Cap where
  size : ℝ
  slope : ℝ

def fixed (c : ℝ) : Cap := ⟨|c|, 0⟩
def Cap.plus (a b : Cap) : Cap := ⟨a.size + b.size, a.slope + b.slope⟩
def Cap.times (a b : Cap) : Cap :=
  ⟨a.size * b.size, a.size * b.slope + a.slope * b.size⟩
def Cap.root (a : Cap) (r : ℝ) : Cap := ⟨√a.size, a.slope / √r⟩
def Cap.recip (a : Cap) (r : ℝ) : Cap := ⟨1/r, a.slope / (r*r)⟩
def Cap.logarithm (a : Cap) (r : ℝ) : Cap := ⟨max a.size (1/r), a.slope / r⟩

/-- Uniform lower bound for squared distance to the sphere. -/
def gap (x : Point) : ℝ := (dot x x - 1)^2 / (2 * (dot x x + 1))

def capDot (x : Point) : Cap :=
  let a : Cap := ⟨1, π⟩
  let b : Cap := ⟨1, 2*π⟩
  (((fixed x.1).times (a.times b)).plus ((fixed x.2.1).times (a.times b))).plus
    ((fixed x.2.2).times a)

def capSq (x : Point) : Cap :=
  (fixed (dot x x + 1)).plus ((fixed 2).times (capDot x))

/-- A computable error constant obtained by propagating uniform bounds through
the arithmetic of the spherical integrand. -/
def integrandCap (x y : Point) : Cap :=
  let jac := (fixed (2*π^2)).times ⟨1,π⟩
  let d := (capSq y).recip (gap y)
  let weight := (fixed 1).plus ((fixed ((dot y y - 1)^2)).times (d.times d))
  let r := (capSq x).root (gap x)
  let radial := (fixed 2).times (r.recip (√(gap x)))
  let logarithm := ((r.plus (capDot x)).plus (fixed 1)).logarithm ((1-dot x x)/2)
  (jac.times weight).times (radial.plus logarithm)

def errorConstant (x y : Point) := (integrandCap x y).slope

def Claim : Prop :=
  ∀ x y : Point, dot x x < 1 → 1 < dot y y →
    Continuous (integrand x y) ∧
    Summable (fun n => |block x y n|) ∧
    HasSum (block x y) (surface x y) ∧
    ∀ n : ℕ, |surface x y - grid x y n| ≤ errorConstant x y * (1/2:ℝ)^n

theorem main : Claim := by
  sorry

end
end OMA.S_mo_488766
