import OMAStatements.S_oeis_a095188

-- Reduction oeis-a095188.R1 of A095188.
-- Credit: @Dugongue

namespace OMA.R_oeis_a095188_R1

open OMA.S_oeis_a095188 (fractionalPrefix)

/-- Every decimal fractional prefix of a natural square root can be computed in `ℕ`. -/
theorem integer_prefix (n k : ℕ) : fractionalPrefix (Real.sqrt (n : ℝ)) k =
    Nat.sqrt ((10 ^ k) ^ 2 * n) - 10 ^ k * Nat.sqrt n := by
  unfold fractionalPrefix
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt]
  have hscale : Real.sqrt (((10 ^ k) ^ 2 * n : ℕ) : ℝ) = (10 : ℝ) ^ k * Real.sqrt (n : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hcast : (10 : ℝ) ^ k * (Nat.sqrt n : ℝ) = ((10 ^ k * Nat.sqrt n : ℕ) : ℝ) := by
    push_cast <;> rfl
  rw [mul_sub, ← hscale, hcast, Nat.floor_sub_natCast, Real.nat_floor_real_sqrt_eq_nat_sqrt]

/-- A pair of integer square comparisons certifies a proposed decimal prefix. -/
theorem prefix_iff_square_bounds (n k p : ℕ) :
    fractionalPrefix (Real.sqrt (n : ℝ)) k = p ↔
      (10 ^ k * Nat.sqrt n + p) ^ 2 ≤ (10 ^ k) ^ 2 * n ∧
        (10 ^ k) ^ 2 * n < (10 ^ k * Nat.sqrt n + p + 1) ^ 2 := by
  rw [integer_prefix, ← Nat.eq_sqrt']
  have hle : 10 ^ k * Nat.sqrt n ≤ Nat.sqrt ((10 ^ k) ^ 2 * n) := by
    apply Nat.le_sqrt'.mpr
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le' n)
  omega

private theorem nonsquare_of_band {s r : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2 * s) :
    ¬ IsSquare (s ^ 2 + r) := by
  rintro ⟨a, ha⟩
  have hsq : s ^ 2 + r = a ^ 2 := by simpa [pow_two] using ha
  have hs := Nat.sqrt_add_eq' s (show r ≤ s + s by omega)
  rw [hsq, Nat.sqrt_eq'] at hs
  subst a
  omega

/-- Prime prefixes beyond the first digit in the lower half of a square interval. -/
def H1 : Prop := ∀ s r : ℕ, 1 ≤ r → r ≤ s →
  ¬ (Nat.sqrt (100 * (s ^ 2 + r)) - 10 * s).Prime →
    ∃ k : ℕ, 2 ≤ k ∧ (Nat.sqrt ((10 ^ k) ^ 2 * (s ^ 2 + r)) - 10 ^ k * s).Prime

/-- Prime prefixes beyond the first digit in the upper half of a square interval. -/
def H2 : Prop := ∀ s r : ℕ, s < r → r ≤ 2 * s →
  ¬ (Nat.sqrt (100 * (s ^ 2 + r)) - 10 * s).Prime →
    ∃ k : ℕ, 2 ≤ k ∧ (Nat.sqrt ((10 ^ k) ^ 2 * (s ^ 2 + r)) - 10 ^ k * s).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095188.main := by
  intro h₁ h₂ n hn
  let s := Nat.sqrt n
  let r := n - s ^ 2
  have hlo : s ^ 2 ≤ n := Nat.sqrt_le' n
  have hhi : n ≤ s ^ 2 + 2 * s := by
    simpa [s, pow_two, two_mul, Nat.add_assoc] using Nat.sqrt_le_add n
  have hr2 : r ≤ 2 * s := by omega
  have hn' : n = s ^ 2 + r := by omega
  have hr : 1 ≤ r := by
    by_contra! h
    apply hn
    exact ⟨s, by rw [← pow_two]; omega⟩
  have hfirst : fractionalPrefix (Real.sqrt (n : ℝ)) 1 = Nat.sqrt (100 * n) - 10 * s := by
    rw [integer_prefix]
    rfl
  by_cases hp : (Nat.sqrt (100 * n) - 10 * s).Prime
  · exact ⟨1, le_rfl, hfirst ▸ hp⟩
  have hp' : ¬ (Nat.sqrt (100 * (s ^ 2 + r)) - 10 * s).Prime := by
    rwa [← hn']
  have hk' : ∃ k : ℕ, 2 ≤ k ∧ (Nat.sqrt ((10 ^ k) ^ 2 * (s ^ 2 + r)) - 10 ^ k * s).Prime := by
    by_cases h : r ≤ s
    · exact h₁ s r hr h hp'
    · exact h₂ s r (lt_of_not_ge h) hr2 hp'
  obtain ⟨k, hk, hpk⟩ := hk'
  rw [← hn'] at hpk
  exact ⟨k, by omega, by rw [integer_prefix]; exact hpk⟩

/-- The exact target implies both integer bands of the reduction. -/
theorem conditions_of_target (h : type_of% @OMA.S_oeis_a095188.main) : H1 ∧ H2 := by
  have hband (s r : ℕ) (hr : 1 ≤ r) (hr2 : r ≤ 2 * s)
      (hp : ¬ (Nat.sqrt (100 * (s ^ 2 + r)) - 10 * s).Prime) :
      ∃ k : ℕ, 2 ≤ k ∧ (Nat.sqrt ((10 ^ k) ^ 2 * (s ^ 2 + r)) - 10 ^ k * s).Prime := by
    obtain ⟨k, hk, hprime⟩ := h (s ^ 2 + r) (nonsquare_of_band hr hr2)
    rw [integer_prefix, Nat.sqrt_add_eq' s (show r ≤ s + s by omega)] at hprime
    have hk' : k ≠ 1 := by
      rintro rfl
      exact hp hprime
    exact ⟨k, by omega, hprime⟩
  exact ⟨fun s r hr hle => hband s r hr (by omega),
    fun s r hlt hle => hband s r (by omega) hle⟩

end OMA.R_oeis_a095188_R1
