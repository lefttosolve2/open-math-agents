import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3
import Mathlib

/-!
Reduction CollatzConjecture.collatz_conjecture.R1.H2.R3.H1.R1 of step
CollatzConjecture.collatz_conjecture.R1.H2.R3.H1 (a lower bound for the linear form
`N log 2 - K log 3`).

Idea. Since `log x ≥ 1 - 1/x`, the real bound follows from the purely integer gap bound
`2^N ≤ 2^100 K^20 (2^N - 3^K)`, i.e. `|2^N - 3^K| ≥ 2^N / (2^100 K^20)`.
That integer statement is split by the size of `K`:
* `H1`: `2 ≤ K ≤ 10000`, a finite computation (only the least `N` with `3^K < 2^N`
  matters, since the gap only grows with `N`);
* `H2`: `K > 10000`, the genuinely hard tail (Baker-type lower bounds for linear forms in
  `log 2, log 3`, e.g. Rhin's bound), now stated without real numbers.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H1_R1

def H1 : Prop :=
  ∀ K N : ℕ, 2 ≤ K → K ≤ 10000 → 3 ^ K < 2 ^ N →
    2 ^ N ≤ 2 ^ 100 * K ^ 20 * (2 ^ N - 3 ^ K)

def H2 : Prop :=
  ∀ K N : ℕ, 10000 < K → 3 ^ K < 2 ^ N →
    2 ^ N ≤ 2 ^ 100 * K ^ 20 * (2 ^ N - 3 ^ K)

/-- The integer gap bound gives the real bound on the linear form in logarithms. -/
lemma real_of_int {K N : ℕ} (hK : 2 ≤ K) (hlt : 3 ^ K < 2 ^ N)
    (hgap : 2 ^ N ≤ 2 ^ 100 * K ^ 20 * (2 ^ N - 3 ^ K)) :
    (1 : ℝ) / ((2 : ℝ) ^ 100 * (K : ℝ) ^ 20) ≤
      (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
  have hle : 3 ^ K ≤ 2 ^ N := hlt.le
  have hgapR : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ 100 * (K : ℝ) ^ 20 * ((2 : ℝ) ^ N - (3 : ℝ) ^ K) := by
    have := (Nat.cast_le (α := ℝ)).mpr hgap
    push_cast [Nat.cast_sub hle] at this
    linarith
  have hC : (0 : ℝ) < (2 : ℝ) ^ 100 * (K : ℝ) ^ 20 := by
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h3 : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have hlog : (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 =
      Real.log ((2 : ℝ) ^ N / (3 : ℝ) ^ K) := by
    rw [Real.log_div h2.ne' h3.ne', Real.log_pow, Real.log_pow]
  rw [hlog]
  have hx : 0 < (2 : ℝ) ^ N / (3 : ℝ) ^ K := div_pos h2 h3
  have hb := Real.one_sub_inv_le_log_of_pos hx
  have hinv : ((2 : ℝ) ^ N / (3 : ℝ) ^ K)⁻¹ = (3 : ℝ) ^ K / (2 : ℝ) ^ N := inv_div _ _
  rw [hinv] at hb
  refine le_trans ?_ hb
  rw [div_le_iff₀ hC, sub_mul, div_mul_eq_mul_div, one_mul, le_sub_iff_add_le,
    ← le_sub_iff_add_le', div_le_iff₀ h2]
  nlinarith [hgapR]

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3.H1 := by
  intro h1 h2 K N hK hlt
  apply real_of_int hK hlt
  by_cases hK0 : K ≤ 10000
  · exact h1 K N hK hK0 hlt
  · exact h2 K N (by omega) hlt

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H1_R1
