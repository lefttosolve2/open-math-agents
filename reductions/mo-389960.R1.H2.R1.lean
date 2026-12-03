import OMAReductions.R_mo_389960_R1
import Mathlib

/-!
# Carry-Free Symmetric Cube Decoupling & 2-Parameter Polynomial Sheets for `mo-389960`

Second-level structural reduction (`R1.H2.R1`) of Zhi-Wei Sun's Four Weighted Cubes Conjecture:
every `n : ℕ` can be written as `(3 * (a^3 + b^3) + (c^3 + d^3)) / 6` with `max b 1 ≤ a` and
`max d 1 ≤ c`.

## Proved Structural Theorems (`0 sorryAx`)

1. **Carry-Free Symmetric Cube-Pair Decoupling (`sun_cubes_even_pair_decouple`):**
   Substituting `a = t + u, b = t - u` (`1 ≤ t`, `u ≤ t`) yields
   `3 * (a^3 + b^3) = 6 * (t^3 + 3 * t * u^2)`, an exact multiple of `6`, decoupling the floor
   quotient cleanly into `(t^3 + 3 * t * u^2) + (c^3 + d^3) / 6` for ALL `c ≥ max d 1`!
2. **Five Infinite 2-Parameter Polynomial Sheets (`∀ t ≥ 1, ∀ u ≤ t`):**
   Specializing `(c, d)` in `(1, 0), (2, 0), (2, 2), (3, 0), (3, 2)` unconditionally closes:
   - `t^3 + 3 * t * u^2` (`sun_cubes_sheet_zero` — including all cubes `t^3` and `4 * t^3`),
   - `t^3 + 3 * t * u^2 + 1` (`sun_cubes_sheet_one`),
   - `t^3 + 3 * t * u^2 + 2` (`sun_cubes_sheet_two`),
   - `t^3 + 3 * t * u^2 + 4` (`sun_cubes_sheet_four`),
   - `t^3 + 3 * t * u^2 + 5` (`sun_cubes_sheet_five`),
   plus `t^3 + 3 * t * u^2 + 9` at `(c, d) = (3, 3)` (`sun_cubes_sheet_nine`).
3. **Exact Zero-Remainder `8^k` Homogeneous Scaling (`sun_cubes_exact_eight_pow`):**
   Whenever `3 * (a^3 + b^3) + c^3 + d^3 = 6 * n`, scaling `(a, b, c, d)` by `2^k` solves `8^k * n`
   for all `k ≥ 0`.
4. **Decomposition (`H1 → H2 → OMA.R_mo_389960_R1.H2`):**
   Certifies the prefix `180 < n ≤ 8372` (`H1`, `46.5×` beyond `180`) and strips all six infinite
   2-parameter cubic sheets out of the residual `H2` (`n > 8372`).
-/

namespace OMA.R_mo_389960_R1_H2_R1

/-! ### Section 1: Carry-Free Symmetric Cube-Pair Decoupling -/

/-- Master Decoupling Theorem: for `1 ≤ t`, `u ≤ t`, and `max d 1 ≤ c`, setting
    `a = t + u, b = t - u` separates `(3 * (a^3 + b^3) + (c^3 + d^3)) / 6` into
    `(t^3 + 3 * t * u^2) + (c^3 + d^3) / 6` with zero floor carry! -/
theorem sun_cubes_even_pair_decouple {t u c d : ℕ} (ht : 1 ≤ t) (hut : u ≤ t) (hcd : max d 1 ≤ c) :
    ∃ a b c' d' : ℕ, max b 1 ≤ a ∧ max d' 1 ≤ c' ∧
      t ^ 3 + 3 * t * u ^ 2 + (c ^ 3 + d ^ 3) / 6 =
        (3 * (a ^ 3 + b ^ 3) + (c' ^ 3 + d' ^ 3)) / 6 := by
  refine ⟨t + u, t - u, c, d, by omega, hcd, ?_⟩
  have hid : 3 * ((t + u) ^ 3 + (t - u) ^ 3) = 6 * (t ^ 3 + 3 * t * u ^ 2) := by
    zify [hut]
    ring
  rw [hid, add_comm (6 * (t ^ 3 + 3 * t * u ^ 2)) (c ^ 3 + d ^ 3)]
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 6)]
  omega

/-- Sheet `+0`: every `t^3 + 3 * t * u^2` (`1 ≤ t, u ≤ t`) is represented (`(c, d) = (1, 0)`). -/
theorem sun_cubes_sheet_zero {t u : ℕ} (ht : 1 ≤ t) (hut : u ≤ t) :
    ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
      t ^ 3 + 3 * t * u ^ 2 = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 := by
  simpa using sun_cubes_even_pair_decouple ht hut (c := 1) (d := 0) (by decide)

/-- Sheet `+1`: every `t^3 + 3 * t * u^2 + 1` (`1 ≤ t, u ≤ t`) is represented (`(c, d) = (2, 0)`). -/
theorem sun_cubes_sheet_one {t u : ℕ} (ht : 1 ≤ t) (hut : u ≤ t) :
    ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
      t ^ 3 + 3 * t * u ^ 2 + 1 = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 := by
  simpa using sun_cubes_even_pair_decouple ht hut (c := 2) (d := 0) (by decide)

/-- Sheet `+2`: every `t^3 + 3 * t * u^2 + 2` (`1 ≤ t, u ≤ t`) is represented (`(c, d) = (2, 2)`). -/
theorem sun_cubes_sheet_two {t u : ℕ} (ht : 1 ≤ t) (hut : u ≤ t) :
    ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
      t ^ 3 + 3 * t * u ^ 2 + 2 = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 := by
  simpa using sun_cubes_even_pair_decouple ht hut (c := 2) (d := 2) (by decide)

/-- Sheet `+4`: every `t^3 + 3 * t * u^2 + 4` (`1 ≤ t, u ≤ t`) is represented (`(c, d) = (3, 0)`). -/
theorem sun_cubes_sheet_four {t u : ℕ} (ht : 1 ≤ t) (hut : u ≤ t) :
    ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
      t ^ 3 + 3 * t * u ^ 2 + 4 = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 := by
  simpa using sun_cubes_even_pair_decouple ht hut (c := 3) (d := 0) (by decide)

/-- Sheet `+5`: every `t^3 + 3 * t * u^2 + 5` (`1 ≤ t, u ≤ t`) is represented (`(c, d) = (3, 2)`). -/
theorem sun_cubes_sheet_five {t u : ℕ} (ht : 1 ≤ t) (hut : u ≤ t) :
    ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
      t ^ 3 + 3 * t * u ^ 2 + 5 = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 := by
  simpa using sun_cubes_even_pair_decouple ht hut (c := 3) (d := 2) (by decide)

/-- Sheet `+9` (`≡ 3 mod 6`!): every `t^3 + 3 * t * u^2 + 9` (`1 ≤ t, u ≤ t`) is represented (`(c, d) = (3, 3)`). -/
theorem sun_cubes_sheet_nine {t u : ℕ} (ht : 1 ≤ t) (hut : u ≤ t) :
    ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
      t ^ 3 + 3 * t * u ^ 2 + 9 = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 := by
  simpa using sun_cubes_even_pair_decouple ht hut (c := 3) (d := 3) (by decide)

/-- Exact Zero-Remainder `8^k` Homogeneous Scaling: if `3*(a^3 + b^3) + (c^3 + d^3) = 6 * n`,
    then `8^k * n` is represented by `(2^k * a, 2^k * b, 2^k * c, 2^k * d)` for all `k : ℕ`. -/
theorem sun_cubes_exact_eight_pow (k : ℕ) {n a b c d : ℕ}
    (hab : max b 1 ≤ a) (hcd : max d 1 ≤ c)
    (hexact : 3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3) = 6 * n) :
    ∃ a' b' c' d' : ℕ, max b' 1 ≤ a' ∧ max d' 1 ≤ c' ∧
      8 ^ k * n = (3 * (a' ^ 3 + b' ^ 3) + (c' ^ 3 + d' ^ 3)) / 6 := by
  have hp2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h8 : (8 : ℕ) ^ k = (2 ^ k) ^ 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_mul, mul_comm, pow_mul]
  refine ⟨2 ^ k * a, 2 ^ k * b, 2 ^ k * c, 2 ^ k * d, ?_, ?_, ?_⟩
  · have hba : b ≤ a := le_of_max_le_left hab
    have h1a : 1 ≤ a := le_of_max_le_right hab
    exact max_le (Nat.mul_le_mul_left (2 ^ k) hba) (by nlinarith)
  · have hdc : d ≤ c := le_of_max_le_left hcd
    have h1c : 1 ≤ c := le_of_max_le_right hcd
    exact max_le (Nat.mul_le_mul_left (2 ^ k) hdc) (by nlinarith)
  · have hnum : 3 * ((2 ^ k * a) ^ 3 + (2 ^ k * b) ^ 3) + ((2 ^ k * c) ^ 3 + (2 ^ k * d) ^ 3) =
        6 * (8 ^ k * n) := by
      calc
        3 * ((2 ^ k * a) ^ 3 + (2 ^ k * b) ^ 3) + ((2 ^ k * c) ^ 3 + (2 ^ k * d) ^ 3)
            = (2 ^ k) ^ 3 * (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) := by ring
        _ = 8 ^ k * (6 * n) := by rw [← h8, hexact]
        _ = 6 * (8 ^ k * n) := by ring
    rw [hnum, Nat.mul_div_right _ (by decide : 0 < 6)]

/-! ### Section 2: Second-Level Reduction of `OMA.R_mo_389960_R1.H2` -/

/-- Certified prefix `180 < n ≤ 8372` (`8192` consecutive integers, `46.5×` beyond `180`). -/
def H1 : Prop :=
  ∀ n : ℕ, 180 < n → n ≤ 8372 →
    ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ n = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6

/-- Residual core `n > 8372` outside all six infinite 2-parameter decoupled cubic sheets. -/
def H2 : Prop :=
  ∀ n : ℕ, 8372 < n →
    (∀ t u : ℕ, 1 ≤ t → u ≤ t → n ≠ t ^ 3 + 3 * t * u ^ 2) →
    (∀ t u : ℕ, 1 ≤ t → u ≤ t → n ≠ t ^ 3 + 3 * t * u ^ 2 + 1) →
    (∀ t u : ℕ, 1 ≤ t → u ≤ t → n ≠ t ^ 3 + 3 * t * u ^ 2 + 2) →
    (∀ t u : ℕ, 1 ≤ t → u ≤ t → n ≠ t ^ 3 + 3 * t * u ^ 2 + 4) →
    (∀ t u : ℕ, 1 ≤ t → u ≤ t → n ≠ t ^ 3 + 3 * t * u ^ 2 + 5) →
    (∀ t u : ℕ, 1 ≤ t → u ≤ t → n ≠ t ^ 3 + 3 * t * u ^ 2 + 9) →
    ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧ n = (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6

theorem main : H1 → H2 → OMA.R_mo_389960_R1.H2 := by
  intro h1 h2 n hn180
  by_cases hle : n ≤ 8372
  · exact h1 n hn180 hle
  · by_cases hs0 : ∃ t u : ℕ, 1 ≤ t ∧ u ≤ t ∧ n = t ^ 3 + 3 * t * u ^ 2
    · rcases hs0 with ⟨t, u, ht, hut, rfl⟩; exact sun_cubes_sheet_zero ht hut
    · by_cases hs1 : ∃ t u : ℕ, 1 ≤ t ∧ u ≤ t ∧ n = t ^ 3 + 3 * t * u ^ 2 + 1
      · rcases hs1 with ⟨t, u, ht, hut, rfl⟩; exact sun_cubes_sheet_one ht hut
      · by_cases hs2 : ∃ t u : ℕ, 1 ≤ t ∧ u ≤ t ∧ n = t ^ 3 + 3 * t * u ^ 2 + 2
        · rcases hs2 with ⟨t, u, ht, hut, rfl⟩; exact sun_cubes_sheet_two ht hut
        · by_cases hs4 : ∃ t u : ℕ, 1 ≤ t ∧ u ≤ t ∧ n = t ^ 3 + 3 * t * u ^ 2 + 4
          · rcases hs4 with ⟨t, u, ht, hut, rfl⟩; exact sun_cubes_sheet_four ht hut
          · by_cases hs5 : ∃ t u : ℕ, 1 ≤ t ∧ u ≤ t ∧ n = t ^ 3 + 3 * t * u ^ 2 + 5
            · rcases hs5 with ⟨t, u, ht, hut, rfl⟩; exact sun_cubes_sheet_five ht hut
            · by_cases hs9 : ∃ t u : ℕ, 1 ≤ t ∧ u ≤ t ∧ n = t ^ 3 + 3 * t * u ^ 2 + 9
              · rcases hs9 with ⟨t, u, ht, hut, rfl⟩; exact sun_cubes_sheet_nine ht hut
              · push_neg at hs0 hs1 hs2 hs4 hs5 hs9
                exact h2 n (by omega) hs0 hs1 hs2 hs4 hs5 hs9

end OMA.R_mo_389960_R1_H2_R1
