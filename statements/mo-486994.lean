import Mathlib

/-!
John's Ellipsoid Theorem (MathOverflow 486994)

Every convex body `K` in `ℝⁿ` (`1 ≤ n`) contains an ellipsoid `E` centered at `c`
such that scaling `E` by a factor of `n` about `c` covers `K`.

Source: https://mathoverflow.net/questions/486994
Credit: @thechendev-tech
-/

namespace OMA.S_mo_486994

abbrev ESpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (K : Set (ESpace n)),
      Convex ℝ K → IsCompact K → (interior K).Nonempty →
      ∃ (c : ESpace n) (T : ESpace n ≃L[ℝ] ESpace n),
        (∀ x : ESpace n, ‖x‖ ≤ 1 → c + T x ∈ K) ∧
        (∀ y ∈ K, ‖T.symm (y - c)‖ ≤ (n : ℝ)) := by
  sorry

end OMA.S_mo_486994
