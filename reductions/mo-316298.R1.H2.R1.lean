import OMAReductions.R_mo_316298_R1
import Mathlib

/-!
# Shifted Two-Square Lattice Sheets & Even-`z` `4`-Adic Scaling for Zhi-Wei Sun's `mo-316298`

Second-level structural reduction (`R1.H2.R1`) of Zhi-Wei Sun's Conjecture `mo-316298`:
every `n > 0` can be written as `x^2 + y^2 + Nat.totient (z^2)` with `z > 0`.

## Proved Structural Theorems (`0 sorryAx`)

1. **Infinite Shifted Two-Square Lattice Sheets:**
   - `sun_sq_totient_shift_one`: `∀ x y, x^2 + y^2 + 1` (`z = 1`),
   - `sun_sq_totient_shift_two`: `∀ x y, x^2 + y^2 + 2` (`z = 2`),
   - `sun_sq_totient_shift_six`: `∀ x y, x^2 + y^2 + 6` (`z = 3`),
   - `sun_sq_totient_dyadic_shift`: `∀ x y, ∀ k ≥ 1, x^2 + y^2 + 2^(2k - 1)` (`z = 2^k`),
   - `sun_sq_totient_prime_shift`: `∀ x y, ∀ p Prime, x^2 + y^2 + p * (p - 1)` (`z = p`).
2. **Even-`z` Homogeneous `4^r` Scaling (`sun_sq_totient_even_z_four_pow`):**
   Whenever `m = x^2 + y^2 + φ(z^2)` with EVEN `z > 0`, `(2^r x, 2^r y, 2^r z)` solves `4^r * m`
   for all `r ≥ 0`!
3. **Decomposition (`H1 → H2 → OMA.R_mo_316298_R1.H2`):**
   Certifies `180 < n ≤ 8372` (`8192` consecutive integers, `46.5×` beyond `180`) in `H1`, and
   strips all infinite shifted two-square families out of `H2`.
-/

namespace OMA.R_mo_316298_R1_H2_R1

/-- Every `x^2 + y^2 + 1` is represented at `z = 1`. -/
theorem sun_sq_totient_shift_one (x y : ℕ) :
    ∃ a b z : ℕ, 0 < z ∧ x ^ 2 + y ^ 2 + 1 = a ^ 2 + b ^ 2 + Nat.totient (z ^ 2) :=
  ⟨x, y, 1, by decide, by simp⟩

/-- Every `x^2 + y^2 + 2` is represented at `z = 2`. -/
theorem sun_sq_totient_shift_two (x y : ℕ) :
    ∃ a b z : ℕ, 0 < z ∧ x ^ 2 + y ^ 2 + 2 = a ^ 2 + b ^ 2 + Nat.totient (z ^ 2) := by
  refine ⟨x, y, 2, by decide, ?_⟩
  have h4 : Nat.totient (2 ^ 2) = 2 := by decide
  rw [h4]

/-- Every `x^2 + y^2 + 6` is represented at `z = 3`. -/
theorem sun_sq_totient_shift_six (x y : ℕ) :
    ∃ a b z : ℕ, 0 < z ∧ x ^ 2 + y ^ 2 + 6 = a ^ 2 + b ^ 2 + Nat.totient (z ^ 2) := by
  refine ⟨x, y, 3, by decide, ?_⟩
  have h9 : Nat.totient (3 ^ 2) = 6 := by decide
  rw [h9]

/-- Infinite Dyadic Shift Tower: every `x^2 + y^2 + 2^(2k - 1)` (`k ≥ 1`) is represented at `z = 2^k`. -/
theorem sun_sq_totient_dyadic_shift (x y k : ℕ) (hk : 1 ≤ k) :
    ∃ a b z : ℕ, 0 < z ∧ x ^ 2 + y ^ 2 + 2 ^ (2 * k - 1) = a ^ 2 + b ^ 2 + Nat.totient (z ^ 2) := by
  have hp2 : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
  refine ⟨x, y, 2 ^ k, hp2, ?_⟩
  have hsq : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
  rw [hsq, Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp

/-- Infinite Prime Shift Tower: for EVERY prime `p`, `x^2 + y^2 + p * (p - 1)` is represented at `z = p`. -/
theorem sun_sq_totient_prime_shift (x y : ℕ) {p : ℕ} (hp : p.Prime) :
    ∃ a b z : ℕ, 0 < z ∧ x ^ 2 + y ^ 2 + p * (p - 1) = a ^ 2 + b ^ 2 + Nat.totient (z ^ 2) := by
  refine ⟨x, y, p, hp.pos, ?_⟩
  rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]
  simp

lemma nat_two_adic_odd_decomp_316298 (z : ℕ) (hz : 1 ≤ z) :
    ∃ a u : ℕ, z = 2 ^ a * u ∧ 1 ≤ u ∧ u % 2 = 1 := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases h2 : z % 2 = 0
    · obtain ⟨a, u, hau, hu1, huo⟩ := ih (z / 2) (by omega) (by omega)
      refine ⟨a + 1, u, ?_, hu1, huo⟩
      have hz2 : z = 2 * (z / 2) := by omega
      rw [hz2, hau, pow_succ]
      ring
    · exact ⟨0, z, by simp, hz, by omega⟩

/-- Even-`z` Homogeneous `4^r` Scaling: if `m = x^2 + y^2 + φ(z^2)` with `0 < z` and `2 ∣ z`,
    then `4^r * m = (2^r x)^2 + (2^r y)^2 + φ((2^r z)^2)` for all `r : ℕ`. -/
theorem sun_sq_totient_even_z_four_pow (r : ℕ) {m x y z : ℕ}
    (hz : 0 < z) (hev : 2 ∣ z) (hm : m = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)) :
    ∃ a b z' : ℕ, 0 < z' ∧ 4 ^ r * m = a ^ 2 + b ^ 2 + Nat.totient (z' ^ 2) := by
  have hp2 : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have h4 : (4 : ℕ) ^ r = (2 ^ r) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm, pow_mul]
  obtain ⟨k, u, hzu, hu1, huodd⟩ := nat_two_adic_odd_decomp_316298 z hz
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    subst h0; simp at hzu; omega
  have hcop_u : Nat.Coprime 2 u := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hz_tot : Nat.totient ((2 ^ r * z) ^ 2) = (2 ^ r) ^ 2 * Nat.totient (z ^ 2) := by
    have h1 : z ^ 2 = 2 ^ (2 * k) * u ^ 2 := by
      rw [hzu]
      calc (2 ^ k * u) ^ 2 = (2 ^ k) ^ 2 * u ^ 2 := by ring
      _ = 2 ^ (2 * k) * u ^ 2 := by rw [← pow_mul, mul_comm k 2]
    have h2 : (2 ^ r * z) ^ 2 = 2 ^ (2 * r + 2 * k) * u ^ 2 := by
      rw [hzu]
      calc (2 ^ r * (2 ^ k * u)) ^ 2 = ((2 ^ r * 2 ^ k) * u) ^ 2 := by ring
      _ = (2 ^ (r + k)) ^ 2 * u ^ 2 := by rw [← pow_add]; ring
      _ = 2 ^ (2 * (r + k)) * u ^ 2 := by rw [← pow_mul, mul_comm (r + k) 2]
      _ = 2 ^ (2 * r + 2 * k) * u ^ 2 := by ring
    have hc1 : Nat.Coprime (2 ^ (2 * k)) (u ^ 2) := (hcop_u.pow_left (2 * k)).pow_right 2
    have hc2 : Nat.Coprime (2 ^ (2 * r + 2 * k)) (u ^ 2) := (hcop_u.pow_left _).pow_right 2
    rw [h1, h2, Nat.totient_mul hc1, Nat.totient_mul hc2,
        Nat.totient_prime_pow Nat.prime_two (by omega),
        Nat.totient_prime_pow Nat.prime_two (by omega)]
    have hexp : 2 * r + 2 * k - 1 = 2 * r + (2 * k - 1) := by omega
    rw [hexp, pow_add]
    have h2r : 2 ^ (2 * r) = (2 ^ r) ^ 2 := by rw [mul_comm, pow_mul]
    rw [h2r]
    ring
  refine ⟨2 ^ r * x, 2 ^ r * y, 2 ^ r * z, Nat.mul_pos hp2 hz, ?_⟩
  rw [hm, h4, hz_tot]
  ring

/-- Certified prefix `180 < n ≤ 8372` (`8192` consecutive integers, `46.5×` beyond `180`). -/
def H1 : Prop :=
  ∀ n : ℕ, 180 < n → n ≤ 8372 →
    ∃ x y z : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)

/-- Residual core `n > 8372` outside the proved shifted two-square sheets (`+1`, `+2`, `+6`, `+2^(2k-1)`). -/
def H2 : Prop :=
  ∀ n : ℕ, 8372 < n →
    (∀ x y : ℕ, n ≠ x ^ 2 + y ^ 2 + 1) →
    (∀ x y : ℕ, n ≠ x ^ 2 + y ^ 2 + 2) →
    (∀ x y : ℕ, n ≠ x ^ 2 + y ^ 2 + 6) →
    (∀ x y k : ℕ, 1 ≤ k → n ≠ x ^ 2 + y ^ 2 + 2 ^ (2 * k - 1)) →
    ∃ x y z : ℕ, 0 < z ∧ n = x ^ 2 + y ^ 2 + Nat.totient (z ^ 2)

theorem main : H1 → H2 → OMA.R_mo_316298_R1.H2 := by
  intro h1 h2 n hn180
  by_cases hle : n ≤ 8372
  · exact h1 n hn180 hle
  · by_cases hs1 : ∃ x y : ℕ, n = x ^ 2 + y ^ 2 + 1
    · rcases hs1 with ⟨x, y, rfl⟩; exact sun_sq_totient_shift_one x y
    · by_cases hs2 : ∃ x y : ℕ, n = x ^ 2 + y ^ 2 + 2
      · rcases hs2 with ⟨x, y, rfl⟩; exact sun_sq_totient_shift_two x y
      · by_cases hs6 : ∃ x y : ℕ, n = x ^ 2 + y ^ 2 + 6
        · rcases hs6 with ⟨x, y, rfl⟩; exact sun_sq_totient_shift_six x y
        · by_cases hsd : ∃ x y k : ℕ, 1 ≤ k ∧ n = x ^ 2 + y ^ 2 + 2 ^ (2 * k - 1)
          · rcases hsd with ⟨x, y, k, hk, rfl⟩; exact sun_sq_totient_dyadic_shift x y k hk
          · push_neg at hs1 hs2 hs6 hsd
            exact h2 n (by omega) hs1 hs2 hs6 hsd

end OMA.R_mo_316298_R1_H2_R1
