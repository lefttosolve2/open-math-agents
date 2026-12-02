import Mathlib

/-!
# A more general version of the Fejér-Riesz theorem

If X is a compact topological space and p(x, z) = ∑_{k=-N}^{N} c_k(x) z^k is a
continuous family of Laurent polynomials of degree at most N that is real and
nonnegative on the unit circle ‖z‖ = 1 for every x ∈ X, then there exists a
continuous family of Laurent polynomials q(x, z) = ∑_{k=-N}^{N} b_k(x) z^k such
that p(x, z) = ‖q(x, z)‖^2 for all x ∈ X and all ‖z‖ = 1.

Source: https://mathoverflow.net/questions/396787
Credit: @thechendev-tech
-/

namespace OMA.S_mo_396787

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (N : ℕ)
      (c : ℤ → C(X, ℂ)),
      (∀ (x : X) (z : ℂ), ‖z‖ = 1 →
        let p := ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k x * z ^ k
        p.im = 0 ∧ 0 ≤ p.re) →
      ∃ b : ℤ → C(X, ℂ),
        ∀ (x : X) (z : ℂ), ‖z‖ = 1 →
          (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k x * z ^ k) =
            ((‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), b k x * z ^ k‖ ^ 2 : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_396787
