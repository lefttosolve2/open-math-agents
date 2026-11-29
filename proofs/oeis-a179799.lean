import OMAStatements.S_oeis_a179799

open OMA.S_oeis_a179799

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a179799.main) := by
  intro h
  have hx (k : ℕ) : 2 ≠ k^2 := by
    rcases le_or_gt k 1 with hk | hk
    · interval_cases k <;> decide
    · intro he
      have hh : 4 ≤ k^2 := Nat.pow_le_pow_left (by omega : 2 ≤ k) 2
      omega
  have hy (k : ℕ) : 45 ≠ k^13 := by
    rcases le_or_gt k 1 with hk | hk
    · interval_cases k <;> decide
    · intro he
      have hh : 2^13 ≤ k^13 := Nat.pow_le_pow_left (by omega : 2 ≤ k) 13
      norm_num at hh
      omega
  have hbad := h 1 2 45 (by decide) 2 (by decide) (by decide) (by decide) hx hy (by decide)
  have hroot : Nat.sqrt (2^13) = 90 :=
    Nat.sqrt_add_eq' 90 (show 92 ≤ 90 + 90 by decide)
  norm_num [recordGap, hroot] at hbad
