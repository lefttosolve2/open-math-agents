import Mathlib

/-!
# Removing points and the Scharaschkin obstruction
Source: https://mathoverflow.net/questions/59994
Credit: @asternberg

Let X be the smooth compactification of U. A positive degree a
available on X gives every sufficiently large multiple on U by
Riemann–Roch and avoidance of the finitely many deleted points.
Deducing equality of the two indices requires just two consecutive
multiples. The obstruction transports contravariantly in the Brauer
class and covariantly in the adelic point. We retain the hypotheses
of the projective result, in particular any finiteness assumption.
-/
namespace OMA.S_mo_59994
theorem main :
    (∀ (U X : Set ℕ), U ⊆ X →
       (∀ a ∈ X, ∃ N, ∀ m : ℕ, N ≤ m → m*a ∈ U) →
       ∀ n : ℕ, (∀ m ∈ U, n ∣ m) ↔ ∀ m ∈ X, n ∣ m) ∧
    ∀ (A B C D T : Type) [Zero T] (j : A → B) (res : C → D)
      (pairU : A → D → T) (pairX : B → C → T),
      (∀ a c, pairU a (res c) = pairX (j a) c) →
      (∀ b, ∃ c, pairX b c ≠ 0) → ∀ a, ∃ d, pairU a d ≠ 0 := by
  sorry
end OMA.S_mo_59994
