import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Relation
import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Single-vertex scaling can change the classical conformal type
Source: https://mathoverflow.net/questions/412611
A constructive counterexample on the question's 10 by 10 periodic grid. Record
its 100 horizontal edge lengths, with every vertical length 1 and every
southwest-to-northeast diagonal of length sqrt 2. The two quadrilaterals below
certify the execution of a vertex scaling, a flip, the inverse scaling at the
same vertex, and the inverse flip. The final lattice has a different number
of shortest vectors; this distinguishes unmarked flat tori up to similarity,
equivalently up to conformal equivalence. The last assertion constructs the
target period lattice and rules out a holomorphic lift for every possible
change of integral basis on the universal covers. A flip alone is an isometry.
-/
namespace OMA.S_mo_412611

/-- A=(0,0), C=(e,0), B=(x,y), D=(u,-v). The last inequalities put the
intersection with BD strictly inside AC, so both diagonals may be flipped. -/
def convexQuad (e x y u v : ℝ) : Prop :=
  0 < e ∧ 0 < y ∧ 0 < v ∧ 0 < x*v+u*y ∧ x*v+u*y < e*(v+y)

/-- Squared boundary lengths in cyclic order AB, BC, CD, DA, and squared BD. -/
def quadData (e x y u v : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (x^2+y^2, (x-e)^2+y^2, (u-e)^2+v^2, u^2+v^2, (x-u)^2+(y+v)^2)

def flipScaleCertificate (h : ℝ) : Prop :=
  ∃ t x y u v X Y U V k : ℝ, 9/10 < t ∧ t < 1 ∧
    convexQuad t x y u v ∧ quadData t x y u v = (2*t^2, 1, 2, t^2, k) ∧
    convexQuad h X Y U V ∧ quadData h X Y U V = (2, 1, 2, 1, k)

abbrev Grid := Fin 100 → ℝ

/-- In this bounded neighborhood every outside triangle survives either scaling:
its unscaled sides are 1, a horizontal length in [1,1.1], and sqrt 2;
even after multiplying two sides by t all lie between 0.9 and 1.5.
The four boundary lengths return to their initial values. -/
def Move (s s' : Grid) : Prop :=
  ∃ i : Fin 100, ∃ h : ℝ, s i = 1 ∧ (∀ j, 1 ≤ s j ∧ s j ≤ 11/10) ∧
    1 < h ∧ h < 11/10 ∧ flipScaleCertificate h ∧ s' = Function.update s i h

/-- Squared period length in the terminal flat parallelogram grid, divided by 100.
The period generators have lengths h and 1, and their sum has length sqrt 2. -/
def periodSq (h : ℝ) (z : ℤ × ℤ) : ℝ :=
  h^2 * (z.1:ℝ)^2 + (1-h^2)*(z.1:ℝ)*(z.2:ℝ) + (z.2:ℝ)^2

def shortVectors (h : ℝ) : Set (ℤ × ℤ) :=
  {z | z ≠ (0,0) ∧ periodSq h z ≤ 1}

theorem main :
    ∃ h : ℝ, 1 < h ∧ h < 11/10 ∧
      Relation.ReflTransGen Move (fun _ => 1) (fun _ => h) ∧
      shortVectors 1 = {(1,0),(-1,0),(0,1),(0,-1)} ∧
      shortVectors h = {(0,1),(0,-1)} ∧
      (∀ z ∈ shortVectors 1, periodSq 1 z = 1) ∧
      (∀ z ∈ shortVectors h, periodSq h z = 1) ∧
      ∃ U : (ℤ × ℤ) →+ ℂ, Function.Injective U ∧
        (∀ z, Complex.normSq (U z) = periodSq h z) ∧
        ∀ A : (ℤ × ℤ) ≃+ (ℤ × ℤ), ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
          (∀ z, f (z+1) = f z+U (A (1,0))) ∧
          (∀ z, f (z+Complex.I) = f z+U (A (0,1))) := by
  sorry

end OMA.S_mo_412611
