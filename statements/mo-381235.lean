import Mathlib

/-!
# Is it possible to classify non-closed subspaces of Hilbert's space?

Source: https://mathoverflow.net/questions/381235
Credit: @pankajarm

What is stated: In the real separable infinite-dimensional Hilbert space H = ℓ²(ℕ, ℝ) (modeled by lp (fun _ : ℕ => ℝ) 2), not all dense hyperplanes lie in a single orbit of the unitary group; specifically, there exist two dense hyperplanes L and M of H such that no linear isometry equivalence U : H ≃ₗᵢ[ℝ] H satisfies L.map U.toLinearMap = M.
Reading choices: A hyperplane of H is formalized as the kernel of a nonzero ℝ-linear functional φ : H →ₗ[ℝ] ℝ, a dense hyperplane additionally satisfies Dense (L : Set H), and unitary operators on real Hilbert space are linear isometry equivalences H ≃ₗᵢ[ℝ] H.
Asks left out: The open-ended classification of general non-closed subspaces and the exact cardinal count of orbits of dense hyperplanes; this settles Question 2 of the post in the negative.
How it is settled: Proved by a cardinality comparison showing |H ≃ₗᵢ[ℝ] H| ≤ continuum (via restriction to a countable dense set), at most continuum non-dense hyperplanes (each closed hyperplane is orthogonal to a nonzero vector in H), and at least 2^continuum hyperplanes (constructed from the linearly independent geometric-sequence family (r^n)_n for r ∈ (0, 1)).
-/

namespace OMA.S_mo_381235

abbrev H : Type := lp (fun _ : ℕ => ℝ) 2

def IsDenseHyperplane (L : Submodule ℝ H) : Prop :=
  Dense (L : Set H) ∧ ∃ φ : H →ₗ[ℝ] ℝ, φ ≠ 0 ∧ L = LinearMap.ker φ

theorem main :
    ∃ L M : Submodule ℝ H,
      IsDenseHyperplane L ∧ IsDenseHyperplane M ∧
        ¬ ∃ U : H ≃ₗᵢ[ℝ] H, L.map U.toLinearMap = M := by
  sorry

end OMA.S_mo_381235
