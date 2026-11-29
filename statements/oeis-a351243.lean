import Mathlib

namespace OMA.S_oeis_a351243

/-- The terms of A147991, generated from 1 by appending a nonzero
balanced ternary digit. -/
inductive Term : ℤ → Prop
  | one : Term 1
  | step {x : ℤ} (hx : Term x) (d : Bool) :
      Term (3 * x + if d then 1 else -1)

/-- The conjecture of Selfridge and Lacampagne recorded in A351243. -/
theorem main : ∀ k : ℕ, ¬ 3 ∣ k → ∃ x y : ℤ,
    Term x ∧ Term y ∧ y = (k : ℤ) * x := by
  sorry

end OMA.S_oeis_a351243
