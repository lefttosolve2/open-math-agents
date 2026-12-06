import OMAStatements.S_mo_380192
import Mathlib

/-!
# Proof of MO 380192: Common factorial denominator for exponential truncations

For `j ≤ k`, `j! ∣ k!` gives `k! = j! * m`, so `k! * (a^j / j!) = (m * a^j : ℤ)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hjk
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hjk
  refine ⟨(m : ℤ) * a ^ j, ?_⟩
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkq : (k.factorial : ℚ) = (j.factorial : ℚ) * (m : ℚ) := by exact_mod_cast hm
  rw [hkq]
  push_cast
  field_simp [hj0]
