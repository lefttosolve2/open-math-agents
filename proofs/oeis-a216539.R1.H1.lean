import OMAReductions.R_oeis_a216539_R1
import Mathlib

/-!
`37` is prime, and for no `d > 0` are `37 - d` and `37 - 2 d` both prime (a finite check over
`d < 37`; for `d ≥ 37` the truncated difference is `0`).
-/

theorem OMA.solution : OMA.R_oeis_a216539_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨d, hd, h⟩
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  by_cases hge : 37 ≤ d
  · have : 37 - d * 1 = 0 := by omega
    rw [this] at h1
    exact Nat.not_prime_zero h1
  · have hlt : d < 37 := by omega
    revert h1 h2
    interval_cases d <;> decide
