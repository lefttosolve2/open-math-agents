import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Set.Card

/-!
# Random coupled double wells with exponentially rare minima

Source: https://mathoverflow.net/questions/304136
Credit: @siddsg7. For a different model and motivation see Dauphin et al.,
Identifying and attacking the saddle point problem in high-dimensional
non-convex optimization, NeurIPS 2014.

Choose a positive vector c and a nonnegative vector a at random, e.g.
independent cᵢ and aᵢ uniform on {1,2}. Give the i-th double well cost
uᵢ = (xᵢ²-1)². Couple the wells by squaring a weighted sum of their costs.
For every draw, sample a critical point uniformly among ALL critical
points. The exact chance of a local minimum is 2^n / 3^n. Hence the
same holds after randomizing the coefficients under any discrete law.
All local minima are global. The other points have descent directions.

This is an existence answer about random functions, with criticality
expressed by zero directional derivatives of a polynomial. No independence
of Hessian eigenvalues is postulated. A descent algorithm need not sample
critical points uniformly. No inference about actual neural nets is made.
-/
namespace OMA.S_mo_304136
noncomputable section
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ

def cost (a x : Vec n) := ∑ i, a i * (x i ^ 2 - 1)^2
def energy (c a x : Vec n) := cost c x + cost a x ^ 2

def Critical (F : Vec n → ℝ) (x : Vec n) : Prop :=
  ∀ v : Vec n, HasDerivAt (fun t : ℝ => F (fun i => x i + t * v i)) 0 0

def Claim : Prop :=
  ∀ (n : ℕ) (c a : Vec n), (∀ i, 0 < c i) → (∀ i, 0 ≤ a i) →
    let F := energy c a
    {x | Critical F x}.encard = 3 ^ n ∧
    {x | IsLocalMin F x}.encard = 2 ^ n ∧
    (∀ x, IsLocalMin F x → Critical F x ∧ ∀ y, F x ≤ F y)
end
theorem main : Claim := by
  sorry
end OMA.S_mo_304136
