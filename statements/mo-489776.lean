import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A quadratic PDE with finite sample counts and infinite mean
Source: https://mathoverflow.net/questions/489776
Credit: Boyu Zhang (question), @siddsg7 (construction and proof).

Does almost sure finiteness control integrability of the solution count?
For the general Lf + Q(f) = ξ in the question it need not, even with
bounded random forcing. Here is a first-order system on the (t,s)-plane.
We count all real fields satisfying the equations pointwise, with the
indicated partial derivatives and three fixed homogeneous point conditions.
In fact all solutions are smooth.

The unknown f has six components (a,u,v,z,x,y). The linear differential
operator L has rows a, v, 0, ∂t u, ∂s u, ∂t z, ∂s z, ∂t x, ∂t y − u,
∂s x + y, ∂s y − x. The only nonzero rows of Q are −au, z²+v²,
uy and −ux in positions 2,3,8,9 respectively. The forcing is constant
in space with entries δ,1,1 at positions 1,3,11 and zero elsewhere.
This is an overdetermined system. The question's Fredholm and Gaussian
examples would impose extra restrictions and are left open here.

At δ=1/(j+1/2) the two rotating components have phase k t + s.
The point data force k to be an integer and z² = 1 − (δ k)² leaves
two choices for each |k| ≤ j. Thus on this family the count is
integrable exactly when the random index j is integrable. Taking
j = 2^n with probability 2^(-n-1) gives the counterexample.
-/

namespace OMA.S_mo_489776
open Real
noncomputable section

structure Fields where
  a : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  v : ℝ → ℝ → ℝ
  z : ℝ → ℝ → ℝ
  x : ℝ → ℝ → ℝ
  y : ℝ → ℝ → ℝ

def δ (j : ℕ) : ℝ := 1 / (j + 1/2 : ℝ)

def Good (j : ℕ) (f : Fields) : Prop :=
  f.x 0 0 = 0 ∧ f.y 0 0 = 0 ∧ f.y π 0 = 0 ∧
  ∀ t s, f.a t s = δ j ∧ f.v t s = f.a t s * f.u t s ∧
    f.z t s ^ 2 + f.v t s ^ 2 = 1 ∧
    HasDerivAt (fun r => f.u r s) 0 t ∧ HasDerivAt (f.u t) 0 s ∧
    HasDerivAt (fun r => f.z r s) 0 t ∧ HasDerivAt (f.z t) 0 s ∧
    HasDerivAt (fun r => f.x r s) (-(f.u t s) * f.y t s) t ∧
    HasDerivAt (fun r => f.y r s) (f.u t s * (f.x t s + 1)) t ∧
    HasDerivAt (f.x t) (-f.y t s) s ∧ HasDerivAt (f.y t) (f.x t s + 1) s

def Solutions (j : ℕ) := {f : Fields // Good j f}

def weight (n : ℕ) : ℝ := 1/2 * (1/2)^n

def Claim : Prop :=
  (∀ j, 0 < δ j ∧ δ j ≤ 2 ∧ Finite (Solutions j) ∧
    Nat.card (Solutions j) = 2*(2*j+1)) ∧
  (∀ (p : ℕ → ℝ) (J : ℕ → ℕ), (∀ n, 0 ≤ p n) → HasSum p 1 →
    (Summable (fun n => p n * Nat.card (Solutions (J n))) ↔
     Summable (fun n => p n * J n))) ∧
  (∀ n, 0 ≤ weight n) ∧ HasSum weight 1 ∧
  ¬ Summable (fun n => weight n * Nat.card (Solutions (2^n)))
end

theorem main : Claim := by
  sorry
end OMA.S_mo_489776
