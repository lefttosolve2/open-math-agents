import OMAStatements.S_mse_3385196
import Mathlib

/-!
# Non-integrality of S / similarity 1 (2S) for Kulczynski similarity (MSE 3385196)

Evaluates `similarity 1 (2 * S) = (2 * S + 1) / (4 * S)` over `ℚ` and shows that
`4 * S ^ 2` cannot be divisible by `2 * S + 1` for `S > 0` because they are coprime.
-/

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k hk
  have hS_ne : (S : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  have h2S_ne : (2 * S + 1 : ℚ) ≠ 0 := by positivity
  have hsim : OMA.S_mse_3385196.similarity 1 (2 * S) = ((2 * S + 1 : ℚ) / (4 * S : ℚ)) := by
    unfold OMA.S_mse_3385196.similarity
    simp only [Nat.cast_one, Nat.gcd_one_left, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hsim, div_div_eq_mul_div, div_eq_iff h2S_ne] at hk
  have hnat : 4 * S ^ 2 = k * (2 * S + 1) := by
    exact_mod_cast (by push_cast; linear_combination hk : ((4 * S ^ 2 : ℕ) : ℚ) = ((k * (2 * S + 1) : ℕ) : ℚ))
  have hdvd : 2 * S + 1 ∣ (2 * S) ^ 2 := by
    refine ⟨k, ?_⟩
    linarith
  have hcop : Nat.Coprime (2 * S + 1) (2 * S) := by
    simp [Nat.add_comm]
  have hdvd1 : 2 * S + 1 ∣ 1 := (hcop.pow_right 2).dvd_of_dvd_mul_left (by simpa using hdvd)
  have hle : 2 * S + 1 ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd1
  omega
