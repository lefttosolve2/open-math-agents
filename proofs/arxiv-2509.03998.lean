import OMAStatements.S_arxiv_2509_03998
import Mathlib

/-!
If `x ≠ 0`, then `(2y)² = x² · 2(2x+1)`, so `x ∣ 2y`; writing `2y = x m` gives
`m² = 2(2x+1)`, so `m` is even and `4 ∣ 4x + 2`, a contradiction.  Hence `x = 0`, then `y = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03998.main := by
  intro x y
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx
      refine ⟨rfl, ?_⟩
      have : y ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · exfalso
      have h2 : (2 * y) ^ 2 = x ^ 2 * (2 * (2 * x + 1)) := by linear_combination 2 * h
      have hd : x ∣ 2 * y := by
        have : x ^ 2 ∣ (2 * y) ^ 2 := ⟨_, h2⟩
        exact (Int.pow_dvd_pow_iff two_ne_zero).1 this
      obtain ⟨m, hm⟩ := hd
      rw [hm, mul_pow] at h2
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      have hm2 : m ^ 2 = 2 * (2 * x + 1) := mul_left_cancel₀ hx2 h2
      have hev : Even (m ^ 2) := ⟨2 * x + 1, by rw [hm2]; ring⟩
      have hme : Even m := (Int.even_pow' two_ne_zero).1 hev
      obtain ⟨k, hk⟩ := hme
      rw [hk] at hm2
      have : 4 * (k ^ 2) = 4 * x + 2 := by linear_combination hm2
      omega
  · rintro ⟨rfl, rfl⟩
    ring
