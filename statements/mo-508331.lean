import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-!
# H¹ orthogonal projection onto zero-trace divergence-free fields
Source: https://mathoverflow.net/questions/508331
Use the two Stokes theorems reproduced there, Boyer & Fabrie
IV.5.2 and IV.5.8, with zero divergence and boundary data.

Here is the corrected induction for every integer k≥1. The ambient
spaces H and Y are H¹ and L² vector fields. V is the closed subspace
in the question. j is inclusion, A k and N k are H^k membership
and norm (values outside H^k are unused). B k and M k do the same
on Y. R u=u−Δu for H² inputs. The bound on R u−j w is the ordinary
triangle inequality and boundedness of second differentiation.

S g is the velocity from the unshifted Dirichlet Stokes problem.
Its weak identity below uses the H¹ inner product, hence the extra
term j(S g). Strictness of ‖j v‖<‖v‖ for nonzero v in V follows
from Poincaré. We prove that S(R u−j(P u)) equals the H¹ projection,
then apply Stokes regularity recursively. The L² estimate at the
base uses the H¹ norm of u. No L² boundedness of this projection
is needed. It remains idempotent on every higher space.
-/

open scoped RealInnerProductSpace
namespace OMA.S_mo_508331

theorem main : ∀ {H Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (V : Submodule ℝ H)
    [V.HasOrthogonalProjection] (j : H →ₗ[ℝ] Y) (R : H → Y) (S : Y → H)
    (A : ℕ → H → Prop) (N : ℕ → H → ℝ)
    (B : ℕ → Y → Prop) (M : ℕ → Y → ℝ) (C : ℕ → ℝ),
    (∀ v ∈ V, v ≠ 0 → ‖j v‖ < ‖v‖) →
    (∀ u, A 0 u ∧ A 1 u ∧ N 0 u = ‖j u‖ ∧ N 1 u = ‖u‖) →
    (∀ k l u, k ≤ l → A l u → A k u ∧ N k u ≤ N l u) →
    (∀ u, A 2 u → ∀ v ∈ V, ⟪R u,j v⟫ = ⟪u,v⟫) →
    (∀ g, S g ∈ V ∧ ∀ v ∈ V, ⟪S g,v⟫ = ⟪g + j (S g),j v⟫) →
    (∀ k, 0 ≤ C k) →
    (∀ k u w, A (k+2) u → A k w → B k (R u - j w) ∧
      M k (R u - j w) ≤ C k * (N (k+2) u + N k w)) →
    (∀ k g, B k g → A (k+2) (S g) ∧ N (k+2) (S g) ≤ C k * M k g) →
    ∀ k ≥ 1, ∃ c : ℝ, 0 ≤ c ∧ ∀ u, A k u →
      A k (V.starProjection u) ∧ N k (V.starProjection u) ≤ c * N k u := by
  sorry

end OMA.S_mo_508331
