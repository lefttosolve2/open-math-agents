import Mathlib

/-!
# Tailoring a downhill road to a noncircular wheel

Source: https://mathoverflow.net/questions/478233 (Max Lonysa Muller)
Credit: @asternberg

The question asks for shapes and their roads without prescribing a dynamical
definition of chaos. Use the no-slip Newton model confirmed in the comments with
as much static friction as needed. We give a class of radial profiles including
an ellipse of axis ratio √2. The whole motion is specified by a single increasing
clock given by quadrature, with unlimited elapsed time and no impacts.

Use orthonormal axes along and perpendicular to the descent line, mass one,
gravity (a,−b), central moment I, initial kinetic energy E. Measure the material
angle from the downward radius towards the positive first axis. The rotation
is clockwise by t. The centre is (S(t),0) and the road is (S(t),−r(t)).
At contact the material radius is (0,−r(t)), so S'=r is exactly no slip.
-/

namespace OMA.S_mo_478233

noncomputable section

def Profile (r : ℝ → ℝ) : Prop :=
  Function.Periodic r Real.pi ∧ Differentiable ℝ r ∧
    ∀ t, 1 ≤ r t ∧ r t ≤ 3/2 ∧ |deriv r t| ≤ 1/2

def ellipse (t : ℝ) := Real.sqrt (2 / (1 + Real.sin t ^ 2))

/-- Squared distance of road point s from centre t, minus the squared
body radius along this ray. The downward component is strictly positive. -/
def clearance (r S : ℝ → ℝ) (t s : ℝ) :=
  (S s - S t)^2 + r s^2 -
    r (t + Real.arctan ((S s - S t) / r s)) ^ 2

/-- Squared angular velocity fixed by conservation of energy. -/
def speedSq (r S : ℝ → ℝ) (a I E t : ℝ) := 2 * (E + a * S t) / (I + r t ^ 2)

/-- Reaction in the first axis. In the second axis the reaction is b.
The angular acceleration in the rolling direction is u'/2. -/
def reactionX (r u : ℝ → ℝ) (a t : ℝ) :=
  deriv r t * u t + r t * (deriv u t / 2) - a

def descent (r S : ℝ → ℝ) (a b I E : ℝ) : Prop :=
  let u := speedSq r S a I E
  (∀ t ≥ 0, 0 < u t ∧ DifferentiableAt ℝ u t ∧
    I * (deriv u t / 2) = -r t * reactionX r u a t ∧
    0 < deriv r t * reactionX r u a t + r t * b ∧
    0 < a * r t + b * deriv r t) ∧
  ∃ T : ℝ → ℝ, T 0 = 0 ∧ StrictMonoOn T (Set.Ici 0) ∧
    (∀ t ≥ 0, HasDerivAt T (1 / Real.sqrt (u t)) t) ∧
    ∀ B : ℝ, ∃ t ≥ 0, B < T t

/-- The three mechanical inequalities are positive normal reaction,
strictly downhill road and positive forward speed (squared).
All other road points are strictly exterior, for every orientation. -/
theorem main :
    (Profile ellipse ∧ ellipse 0 ≠ ellipse (Real.pi / 2)) ∧
    ∀ r, Profile r →
      ∃ S : ℝ → ℝ, S 0 = 0 ∧ (∀ t, HasDerivAt S (r t) t) ∧
        (∀ t s, t ≠ s → (S s - S t)^2 / 4 ≤ clearance r S t s ∧
          0 < clearance r S t s) ∧
        ∀ a b I E : ℝ, 0 < a → a ≤ b → b < 2*a → 0 < I → 0 < E →
          descent r S a b I E := by
  sorry

end
end OMA.S_mo_478233
