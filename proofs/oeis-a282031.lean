import OMAStatements.S_oeis_a282031
import Mathlib

/-!
# A282031: Baruchel's identity `-3·A122858 - A229616 + 4·A282031 = 0`

For `n = 0` the three sequences are `1`, and `-3 - 1 + 4 = 0`.

For `n ≥ 1` all three are divisor sums `Σ_{d ∣ n} c(d) · d`, so the combination is
`12 · Σ_{d ∣ n} d · (2(-1)^d + w(d) + c(d))` with `w` the period-6 weights of A229616 and
`c(d) = -2` if `3 ∣ d`, else `1`. The bracket vanishes for every `d`; it only depends on `d mod 6`:

| `d mod 6` | `2(-1)^d` | `w(d)` | `c(d)` |
|---|---|---|---|
| 0 | 2 | 0 | -2 |
| 1 | -2 | 1 | 1 |
| 2 | 2 | -3 | 1 |
| 3 | -2 | 4 | -2 |
| 4 | 2 | -3 | 1 |
| 5 | -2 | 1 | 1 |
-/

namespace OMA.S_oeis_a282031

/-- The bracket vanishes for every `d` (check of the six residues mod 6). -/
lemma bracket (d : ℕ) :
    2 * (-1 : ℤ) ^ d + weight229616 d + (if d % 3 = 0 then (-2 : ℤ) else 1) = 0 := by
  have hpar : (-1 : ℤ) ^ d = if d % 2 = 0 then 1 else -1 := by
    rcases Nat.even_or_odd d with h | h
    · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]
    · rw [h.neg_one_pow, if_neg (by have := Nat.odd_iff.mp h; omega)]
  rw [hpar]
  unfold weight229616
  have h6 : d % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h2 : d % 2 = d % 6 % 2 := (Nat.mod_mod_of_dvd d (by norm_num)).symm
  have h3 : d % 3 = d % 6 % 3 := (Nat.mod_mod_of_dvd d (by norm_num)).symm
  rw [h2, h3]
  generalize d % 6 = r at h6 ⊢
  interval_cases r <;> rfl

end OMA.S_oeis_a282031

open OMA.S_oeis_a282031 in
theorem OMA.solution : type_of% @OMA.S_oeis_a282031.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [A122858, A229616, A282031]
  · simp only [A122858, A229616, A282031, if_neg hn.ne']
    -- combine the three divisor sums into one and use that every summand vanishes
    have hsum : ∑ d ∈ n.divisors, (24 * ((-1 : ℤ) ^ d * (d : ℤ)) + 12 * (weight229616 d * (d : ℤ)) +
        12 * ((if d % 3 = 0 then (-2 : ℤ) else 1) * (d : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      have := bracket d
      linear_combination 12 * (d : ℤ) * this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at hsum
    linarith
