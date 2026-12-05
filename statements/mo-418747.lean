import Mathlib

/-!
# Trying to prove a seemingly easy fact on ideals of ternary C*-algebras

Source: https://mathoverflow.net/questions/418747 (Math Lover, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "Recall that a `C*`-ternary ring is a complex Banach space `M`, equipped with a
ternary product `(x, y, z) → [x, y, z]` of `M³` into `M` which is linear in the outer variables,
conjugate linear in the middle variable, associative in the sense that
`[[x, y, z], u, v] = [x, y, [z, u, v]] = [x, [u, z, y], v]` and also satisfies
`‖[x, x, x]‖ = ‖x‖³` and `‖[x, y, z]‖ ≤ ‖x‖ ‖y‖ ‖z‖`. According to definition 4.1 of the same
paper [Abadie and Ferraro, Applications of ternary rings to `C*`-algebras], a subspace `I` of
`M` is called an ideal of `M` provided `[I, M, M] + [M, M, I] ⊂ I`. After the definition of
ideal the following fact is given without proof:

Let `I` be a closed ideal of `M` then `[M, I, M] ⊂ I`.

I don't see an immediate proof of this fact. Can someone give the proof?"

`main` states the fact, with the definitions exactly as recalled in the source.

Reading choices, where the source leaves something implicit:
* A subspace is a complex linear subspace, and "closed" is closed for the norm topology.
* `[I, M, M] + [M, M, I] ⊂ I` means that `[a, x, y]` and `[x, y, a]` lie in `I` for all `a ∈ I`
  and `x, y ∈ M`; `[M, I, M] ⊂ I` means that `[x, a, y] ∈ I` for all `a ∈ I` and `x, y ∈ M`.

Status (not part of the statement): no answer was posted. The fact is stated without proof in
the cited paper. A comment suggests that the proof uses the bimodule structure of `M` over
its left and right `C*`-algebras, and questions whether the definition recalled in the source
contains everything that is needed.
-/

namespace OMA.S_mo_418747

universe u

/-- The ternary product `br x y z = [x, y, z]` makes the complex normed space `M` a
`C*`-ternary ring, in the sense recalled in the source. -/
structure IsCStarTernary {M : Type u} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (br : M → M → M → M) : Prop where
  /-- Additive in the first variable. -/
  add_left : ∀ x x' y z, br (x + x') y z = br x y z + br x' y z
  /-- Homogeneous in the first variable. -/
  smul_left : ∀ (c : ℂ) x y z, br (c • x) y z = c • br x y z
  /-- Additive in the middle variable. -/
  add_mid : ∀ x y y' z, br x (y + y') z = br x y z + br x y' z
  /-- Conjugate homogeneous in the middle variable. -/
  smul_mid : ∀ (c : ℂ) x y z, br x (c • y) z = (starRingEnd ℂ c) • br x y z
  /-- Additive in the third variable. -/
  add_right : ∀ x y z z', br x y (z + z') = br x y z + br x y z'
  /-- Homogeneous in the third variable. -/
  smul_right : ∀ (c : ℂ) x y z, br x y (c • z) = c • br x y z
  /-- Associativity: `[[x, y, z], u, v] = [x, y, [z, u, v]]`. -/
  assoc : ∀ x y z u v, br (br x y z) u v = br x y (br z u v)
  /-- Associativity: `[[x, y, z], u, v] = [x, [u, z, y], v]`. -/
  assoc' : ∀ x y z u v, br (br x y z) u v = br x (br u z y) v
  /-- `‖[x, x, x]‖ = ‖x‖³`. -/
  norm_cube : ∀ x, ‖br x x x‖ = ‖x‖ ^ 3
  /-- `‖[x, y, z]‖ ≤ ‖x‖ ‖y‖ ‖z‖`. -/
  norm_le : ∀ x y z, ‖br x y z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖

theorem main :
    ∀ (M : Type u) [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
      (br : M → M → M → M), IsCStarTernary br →
      ∀ I : Submodule ℂ M, IsClosed (I : Set M) →
        (∀ a ∈ I, ∀ x y : M, br a x y ∈ I ∧ br x y a ∈ I) →
        ∀ a ∈ I, ∀ x y : M, br x a y ∈ I := by
  sorry

end OMA.S_mo_418747
