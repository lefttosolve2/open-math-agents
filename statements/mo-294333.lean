import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith

/-!
# Green identity, operator domains and reciprocity for variable coefficients

Source https://mathoverflow.net/questions/294333 by chloros2.
Argument and formalization by @siddsg7.

Use real pairings. D is the class with integration by parts available,
H the volume L² space, V the vector-field L² space and B the boundary
L² space. U is inclusion, L = div(Λ grad) − a, T is trace, and N is
outward conormal derivative n · Λ grad. The inputs are symmetry of the
two multipliers and one integration by parts, valid for example on a
smooth bounded domain with smooth data. No derivatives of Λ are dropped.

1. The proposed boundary expression is correct with the normal contraction.
2. Zero flux means Λ grad is tangent to the boundary. This applies to
   the Laplacian too. The cancellation establishes symmetry, which alone
   does not establish self-adjointness. For a densely defined realization
   we use equality with its adjoint graph. We give a sufficient shifted
   range test, and a counterexample family. Set Λ = a = 0 on a ball and
   take C² functions vanishing at the boundary. The L² class of the
   constant one is missing (continuous representatives agreeing almost
   everywhere agree everywhere), but belongs to the adjoint domain.
3. Reciprocity holds off the diagonal for a Green inverse with either
   homogeneous condition. It need not exist. For example for the Neumann
   Laplacian the constant one is a zero mode and no source of mass one
   can be in the range. One would have to remove this mode and normalize.
4. For LG = +δ the sign in front of the conormal term is plus.

The last two results use regularized poles. If L(G x n) is a smooth
approximate delta at x, the mutual volume pairings converge to the
off-diagonal kernel values when the inverse kernel is continuous there
(use normalized mollifiers supported on shrinking balls and average the
kernel over their product). In the last formula the limits are respectively
the value of u, the volume integral against the Green function, and the
boundary integral of the prescribed trace against its conormal derivative.
They are explicit hypotheses, so no integration by parts at a pole or
unconditional kernel existence is presumed. For background on the analytic
inputs see McLean, Strongly Elliptic Systems and Boundary Integral Equations.
-/

namespace OMA.S_mo_294333
open Filter Topology
open scoped RealInnerProductSpace

def GraphEquality {D H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U L : D → H) (dom : D → Prop) : Prop :=
  ∀ y z : H, (∀ v, dom v → ⟪L v, y⟫ = ⟪U v, z⟫) ↔
    ∃ u, dom u ∧ U u = y ∧ L u = z

def Claim : Prop :=
  ∀ {D H V B : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (U L : D → H) (T N : D → B) (grad : D → V) (A : V → V) (a : H → H),
    (∀ p q, ⟪p, A q⟫ = ⟪q, A p⟫) →
    (∀ x y, ⟪x, a y⟫ = ⟪y, a x⟫) →
    (∀ u v, ⟪U v, L u⟫ = ⟪T v, N u⟫ - ⟪grad v, A (grad u)⟫ - ⟪U v, a (U u)⟫) →
    (∀ u v, ⟪U v, L u⟫ - ⟪L v, U u⟫ = ⟪T v, N u⟫ - ⟪T u, N v⟫) ∧
    (∀ dom : D → Prop, ((∀ u, dom u → T u = 0) ∨ (∀ u, dom u → N u = 0)) →
      (∀ u v, dom u → dom v → ⟪U v, L u⟫ = ⟪L v, U u⟫) ∧
      (∀ c : ℝ, (∀ f : H, ∃ u, dom u ∧ L u - c • U u = f) → GraphEquality U L dom) ∧
      ((∀ u, dom u → L u = 0) → (∃ y, ∀ u, dom u → U u ≠ y) → ¬GraphEquality U L dom) ∧
      (∀ w, dom w → L w = 0 → ∀ f, ⟪U w, f⟫ ≠ 0 → ¬∃ u, dom u ∧ L u = f) ∧
      (∀ {X : Type} (G : X → ℕ → D) (K : X → X → ℝ), (∀ x n, dom (G x n)) →
        (∀ x y, x ≠ y → Tendsto (fun n => ⟪U (G y n), L (G x n)⟫) atTop (𝓝 (K x y))) →
        ∀ x y, x ≠ y → K x y = K y x)) ∧
    (∀ (u : D) (f : H) (h : B) (g : ℕ → D) (value bulk flux : ℝ),
      L u = f → T u = h → (∀ n, T (g n) = 0) →
      Tendsto (fun n => ⟪L (g n), U u⟫) atTop (𝓝 value) →
      Tendsto (fun n => ⟪U (g n), f⟫) atTop (𝓝 bulk) →
      Tendsto (fun n => ⟪h, N (g n)⟫) atTop (𝓝 flux) →
      value = bulk + flux)

theorem main : Claim := by
  sorry

end OMA.S_mo_294333
