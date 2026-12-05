import Mathlib

/-!
# Construction of a function by transfinite recursion

Source: https://mathoverflow.net/questions/424382
Credit: @marcusbuffett
-/

namespace OMA.S_mo_424382

open scoped BigOperators

open Set

abbrev PerfectRealSet := {P : Set ℝ // Perfect P ∧ P.Nonempty}

-- The posted argument tries to arrange a point outside K, which would
-- witness noncontainment. State both the literal and intended conclusions.
theorem main :
    (∀ K : PerfectRealSet, K.val ≠ univ →
      ¬ ∃ g : ℝ → ℝ, ∀ (i : ℝ) (P : PerfectRealSet),
        (fun x => g x + i) '' P.val ⊂ K.val) ∧
    (∀ (f : ℝ → ℝ → ℝ) (K : PerfectRealSet),
      (∃ g : ℝ → ℝ, ∀ (i : ℝ) (P : PerfectRealSet),
        ¬ (fun x => g x + f i x) '' P.val ⊆ K.val) ↔ K.val ≠ univ) := by
  sorry

end OMA.S_mo_424382
