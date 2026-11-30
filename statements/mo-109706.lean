import Mathlib

/-!
# Sharp permutation bound for the unnormalized discrete Fourier transform

MathOverflow question 109706, Mark Lewko's answer and Alexander Chervov's
observation about positive inputs. https://mathoverflow.net/a/109710

Every permutation has Fourier peak at most the sum of the original entry norms.
For nonnegative real entries, every permutation attains the bound at frequency
zero, so even optimizing over permutations cannot improve the uniform bound.
-/

open scoped BigOperators

namespace OMA.S_mo_109706

theorem main : ∀ (n : ℕ) [NeZero n],
    (∀ (x : ZMod n → ℂ) (σ : Equiv.Perm (ZMod n)),
      ‖ZMod.dft (x ∘ σ)‖ ≤ ∑ j, ‖x j‖) ∧
    (∀ (x : ZMod n → ℝ), (∀ j, 0 ≤ x j) → ∀ (σ : Equiv.Perm (ZMod n)),
      ‖ZMod.dft ((fun j ↦ (x j : ℂ)) ∘ σ)‖ = ∑ j, x j) := by
  sorry

end OMA.S_mo_109706
