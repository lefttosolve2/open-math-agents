import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Prescribing wave data on the cap and the lateral face of a cone

Source https://mathoverflow.net/questions/343816 (Ali).
Solution and formalization by @siddsg7. For broader context on characteristic
data see Bär and Tagne Wafo, arXiv:1408.4995. Here we use a direct polynomial
construction for the flat cone. The answer in the finite-energy class is yes.

Set t = 1 - z. Our domain is the EXPANDING region |x| < t, 1/2 < t < 1.
Let H be the space of final data on the unit disk, H¹ modulo constants times
L², with squared norm the integral of |∇u|² + |u_t|². Let L be H¹ modulo
constants with gradient norm on this disk, parametrizing the full cone by
x ↦ (x,|x|). Use H₀ and L₀ for the same spaces at radius 1/2. The cap map
takes final data to the earlier disk data. The cut map restricts the trace.

Here are the analytic inputs to the formal theorem. Solve backwards from the
final disk by extending data and using the ordinary flat Cauchy problem.
Finite speed makes the wave inside the cone independent of the extension.
The full and smaller cone traces T and T₀ are linear isometries. Indeed, for
smooth waves the derivative of energy in the growing disk is the integral
on its rim of (u_t + u_r)² + |∇_tan u|², by integration by parts. This is
exactly the squared spatial gradient of the pulled-back cone trace. Integrate
from 0, where energy tends to zero, then pass by smooth density to energy
data. The traces are compatible by finite speed. Representatives can be
fixed by the final disk mean, since the rim trace agrees with that of the
disk and the gradient controls H¹ modulo constants. The energy spaces are
complete by Poincaré. Neither trace is assumed onto.

Take P to be polynomials in x₁,x₂,t, Gr d the homogeneous part of degree d,
B the wave operator, Q multiplication by t² - x₁² - x₂² and S restriction
to the cone. The commutator is the product rule and Euler's identity.
Spatial polynomials alone have dense restriction by smooth approximation
and C¹ polynomial approximation on a box. Polynomial waves are realized
by their own final data.

For b = (f,-g), paste T₀ b to h on the outer annulus, choosing the inner
trace representative with rim value f. Matching Sobolev traces give an H¹
function l with cut l = T₀ b. The conclusion gives the unique final state
modulo constants. Choose the constant to recover f, which also recovers h
by the common rim. This proves solvability without imposing a second
compatibility condition on the velocity.

The last equivalence includes the constants explicitly. F and A are H¹
functions on the cap and the lateral annulus normalized to have zero mean
on their common rim. G is the velocity space L² (the coordinates use the
z derivative). R is the mean-zero rim trace space. A full displacement or
lateral datum is a normalized function paired with its rim mean. A wave is
its energy class paired with its rim mean. The maps rim, edge and inner
are the respective rim traces. The two assumptions on side are precisely
Sobolev matching and gluing of the inner disk and annulus.
-/

namespace OMA.S_mo_343816

structure Rules {P : Type} [AddCommGroup P] [Module ℝ P] (B Q : Module.End ℝ P)
    (Gr : ℕ → Submodule ℝ P) : Prop where
  raise : ∀ d, ∀ p ∈ Gr d, Q p ∈ Gr (d + 2)
  low : ∀ d, ∀ p ∈ Gr (d + 2), B p ∈ Gr d
  base : ∀ d, d < 2 → ∀ p ∈ Gr d, B p = 0
  comm : ∀ d, ∀ p ∈ Gr d, B (Q p) = Q (B p) + (4 * (d : ℝ) + 6) • p

def Claim : Prop :=
  ∀ {P H L H₀ L₀ : Type} [AddCommGroup P] [Module ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    [NormedAddCommGroup L₀] [NormedSpace ℝ L₀]
    (B Q : Module.End ℝ P) (Gr : ℕ → Submodule ℝ P), Rules B Q Gr →
    ∀ (S : P →ₗ[ℝ] L), (∀ p, S (Q p) = 0) →
    Dense ((Submodule.span ℝ {y : L | ∃ d, ∃ p ∈ Gr d, S p = y}) : Set L) →
    ∀ (T : H →ₗᵢ[ℝ] L) (T₀ : H₀ →ₗᵢ[ℝ] L₀) (cap : H → H₀) (cut : L → L₀),
    (∀ p, B p = 0 → ∃ a, T a = S p) → (∀ a, cut (T a) = T₀ (cap a)) →
    (∀ d, ∀ p ∈ Gr d, ∃ v, B v = 0 ∧ S v = S p) ∧
    (∀ b l, cut l = T₀ b → ∃! a, T a = l ∧ cap a = b) ∧
    ∀ {F G A R : Type} (data : H₀ ≃ F × G) (side : L → A)
      (rim : F → R) (edge : A → R) (inner : L₀ → R),
      (∀ b, inner (T₀ b) = rim (data b).1) →
      (∀ l, inner (cut l) = edge (side l)) →
      (∀ i h, inner i = edge h → ∃! l, cut l = i ∧ side l = h) →
      ∀ (f : F × ℝ) (g : G) (h : A × ℝ),
        (rim f.1 = edge h.1 ∧ f.2 = h.2) ↔
        ∃! w : H × ℝ, ((data (cap w.1)).1, w.2) = f ∧
          (data (cap w.1)).2 = g ∧ (side (T w.1), w.2) = h

theorem main : Claim := by
  sorry

end OMA.S_mo_343816
