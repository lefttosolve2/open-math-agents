import OMAStatements.S_oeis_a002120
import Mathlib

/-!
# OEIS A002120: the stated characterization does not determine `a 0`

`IsA002120 a` constrains `a 1`, `a 2` and, for `n > 2`, the values `a n`, `a (n - 2)` and
`a (n - q)` for primes `3 ≤ q < n`. Every index used is at least `1`, so `a 0` is never
constrained. If `a` satisfies `IsA002120`, so does `Function.update a 0 (a 0 + 1)`, which is a
different function. Hence there is no unique such `a`.
-/

open OMA.S_oeis_a002120 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002120.main) := by
  rintro ⟨a, ⟨h1, h2, hrec⟩, huniq⟩
  set b : ℕ → ℤ := Function.update a 0 (a 0 + 1) with hb
  have hba : ∀ m, m ≠ 0 → b m = a m := fun m hm => Function.update_of_ne hm _ _
  have hB : IsA002120 b := by
    refine ⟨by rw [hba 1 one_ne_zero, h1], by rw [hba 2 two_ne_zero, h2], fun n hn => ?_⟩
    rw [hba n (by omega), hba (n - 2) (by omega)]
    rw [Finset.sum_congr rfl fun q hq => hba (n - q) (by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
      omega)]
    exact hrec n hn
  have := congrFun (huniq b hB) 0
  rw [hb, Function.update_self] at this
  omega
