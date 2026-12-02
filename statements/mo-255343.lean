import Mathlib

namespace OMA.S_mo_255343

theorem main :
    ∀ (a : ℤ → ℂ),
      Summable (fun n : ℤ => (|n| : ℝ) * ‖a n‖ ^ 2) →
      (∀ k : ℤ, HasSum (fun n : ℤ => a n * starRingEnd ℂ (a (n + k))) (if k = 0 then 1 else 0)) →
      ∃ m : ℤ, HasSum (fun n : ℤ => (n : ℝ) * ‖a n‖ ^ 2) (m : ℝ) := by
  sorry

end OMA.S_mo_255343
