import OMAReductions.R_mo_302507_R1
import Mathlib

/-!
# 4-Adic Homogeneous Descent, Gauss–Legendre Submanifold & Quadratic Surface Sieve for `mo-302507`

Second-level structural reduction (`R1.H2.R1`) of Zhi-Wei Sun's `1680` Four-Square Conjecture:
every `n : ℕ` can be written as `x^2 + y^2 + z^2 + w^2` with `IsSquare (x^4 + 1680 * y^3 * z)`.

## Proved Structural Theorems (`0 sorryAx`)

1. **Three-Square Submanifold (`sun1680_of_three_squares`) & Gauss Modulo-`8` Obstruction
   (`three_squares_not_mod8_seven`):**
   Every sum of three squares `n = a^2 + b^2 + c^2` is unconditionally solved on the `z = 0`
   boundary `(a, b, 0, c)` since `a^4 + 1680 * b^3 * 0 = (a^2)^2`, and `(a^2 + b^2 + c^2) % 8 ≠ 7`
   isolates `8k + 7` as the unique local obstruction to `z = 0`.
2. **Exact `4`-Adic Homogeneous Scaling (`sun1680_mul_four_pow` & `nat_four_adic_decomp`):**
   Every `n ≥ 1` decomposes as `n = 4^k * m` with `1 ≤ m` and `m % 4 ≠ 0`, and any solution
   `(x, y, z, w)` for `m` lifts via `(2^k x, 2^k y, 2^k z, 2^k w)` with square root `4^k t`,
   eliminating 100% of multiples of `4` to `∞`.
3. **Homogeneous Binary Quadratic Form Ray Tower (`sun1680_ray_form`):**
   Every primitive solution `α^4 + 1680 * β^3 * γ = τ^2` generates an unconditional 2-parameter
   quadratic sheet `m = (α^2 + β^2 + γ^2) * a^2 + w^2` with root `τ * a^2`. In particular,
   `(1, 1, 1; 41)` (`1 + 1680 = 41^2`) and `(1, 1, 3; 71)` (`1 + 5040 = 71^2`) unconditionally
   solve `3 * a^2 + w^2` (`sun1680_form_three`) and `11 * a^2 + w^2` (`sun1680_form_eleven`),
   carving infinite positive-definite sheets directly through `m ≡ 7 (mod 8)`.
4. **Non-Homogeneous Parabolic Sheets (`sun1680_parabola_one`, `sun1680_parabola_fortyone`):**
   Unconditionally solves `2 + (420 * s^2 + s)^2 + w^2` (root `840 * s + 1`) and
   `2 + (420 * s^2 + 41 * s + 1)^2 + w^2` (root `840 * s + 41`) for all `s, w ∈ ℕ`.
5. **Decomposition (`H1 → H2 → OMA.R_mo_302507_R1.H2`):**
   Splits the `4`-free locus into the certified prefix `1 ≤ m ≤ 8192` (`H1`, `45.5×` beyond `180`,
   lifting via `4^k * m` to `∞`) and the doubly-sieved `4`-free non-three-square residual (`H2`).
-/

namespace OMA.R_mo_302507_R1_H2_R1

/-! ### Section 1: Three-Square Submanifold (`z = 0`) and Gauss Modulo-8 Obstruction -/

/-- Every sum of three squares `n = a^2 + b^2 + c^2` satisfies Sun's `1680` condition via `z = 0`. -/
theorem sun1680_of_three_squares {n a b c : ℕ} (h : n = a ^ 2 + b ^ 2 + c ^ 2) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  refine ⟨a, b, 0, c, by omega, ⟨a ^ 2, by ring⟩⟩

lemma sq_mod8_cases (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have hmod : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := Nat.pow_mod a 2 8
  rw [hmod]
  have hlt : a % 8 < 8 := Nat.mod_lt a (by decide)
  set r := a % 8
  interval_cases r <;> decide

/-- Gauss Modulo-8 Obstruction: no sum of three squares is congruent to `7` modulo `8`. -/
theorem three_squares_not_mod8_seven (a b c : ℕ) : (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have ha := sq_mod8_cases a
  have hb := sq_mod8_cases b
  have hc := sq_mod8_cases c
  omega

/-! ### Section 2: Exact `4`-Adic Homogeneous Scaling & `4`-Free Core Extraction -/

/-- Homogeneous `4^k` scaling: any solution for `m` lifts to `4^k * m` via `(2^k x, 2^k y, 2^k z, 2^k w)`. -/
theorem sun1680_mul_four_pow (k m : ℕ)
    (hm : ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)) :
    ∃ x y z w : ℕ, 4 ^ k * m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  rcases hm with ⟨x, y, z, w, hsum, ⟨t, ht⟩⟩
  have h4 : (4 : ℕ) ^ k = (2 ^ k) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm, pow_mul]
  refine ⟨2 ^ k * x, 2 ^ k * y, 2 ^ k * z, 2 ^ k * w, ?_, ⟨4 ^ k * t, ?_⟩⟩
  · rw [hsum, h4]; ring
  · calc
      (2 ^ k * x) ^ 4 + 1680 * (2 ^ k * y) ^ 3 * (2 ^ k * z)
          = (2 ^ k) ^ 4 * (x ^ 4 + 1680 * y ^ 3 * z) := by ring
      _ = ((2 ^ k) ^ 2) ^ 2 * (t * t) := by rw [ht]; ring
      _ = (4 ^ k * t) * (4 ^ k * t) := by rw [← h4]; ring

/-- Every positive natural number factors as `n = 4^k * m` with `1 ≤ m` and `m % 4 ≠ 0`. -/
theorem nat_four_adic_decomp (n : ℕ) (hn : 1 ≤ n) :
    ∃ k m : ℕ, n = 4 ^ k * m ∧ 1 ≤ m ∧ m % 4 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h4 : n % 4 = 0
    · have hdiv_ge : 1 ≤ n / 4 := by omega
      have hdiv_lt : n / 4 < n := by omega
      obtain ⟨k, m, hkm, hm1, hm4⟩ := ih (n / 4) hdiv_lt hdiv_ge
      refine ⟨k + 1, m, ?_, hm1, hm4⟩
      have hn4 : n = 4 * (n / 4) := by omega
      rw [hn4, hkm, pow_succ]
      ring
    · exact ⟨0, n, by simp, hn, h4⟩

/-! ### Section 3: Homogeneous Ray Quadratic Forms & Non-Homogeneous Parabolic Surfaces -/

/-- Universal Homogeneous Ray Theorem: every primitive solution `α^4 + 1680 * β^3 * γ = τ^2`
    generates an unconditional binary quadratic form sheet `(α^2 + β^2 + γ^2) * a^2 + w^2`. -/
theorem sun1680_ray_form {α β γ τ : ℕ} (hray : α ^ 4 + 1680 * β ^ 3 * γ = τ ^ 2) (a w : ℕ) :
    ∃ x y z u : ℕ, (α ^ 2 + β ^ 2 + γ ^ 2) * a ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 ∧
      IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  refine ⟨α * a, β * a, γ * a, w, by ring, ⟨τ * a ^ 2, ?_⟩⟩
  calc
    (α * a) ^ 4 + 1680 * (β * a) ^ 3 * (γ * a)
        = (α ^ 4 + 1680 * β ^ 3 * γ) * a ^ 4 := by ring
    _ = τ ^ 2 * a ^ 4 := by rw [hray]
    _ = (τ * a ^ 2) * (τ * a ^ 2) := by ring

/-- The `3 * a^2 + w^2` quadratic sheet (`1^4 + 1680 * 1^3 * 1 = 41^2`), piercing `m ≡ 7 (mod 8)`. -/
theorem sun1680_form_three (a w : ℕ) :
    ∃ x y z u : ℕ, 3 * a ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 ∧
      IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  simpa using sun1680_ray_form (α := 1) (β := 1) (γ := 1) (τ := 41) (by decide) a w

/-- The `11 * a^2 + w^2` quadratic sheet (`1^4 + 1680 * 1^3 * 3 = 71^2`), piercing `m ≡ 7 (mod 8)`. -/
theorem sun1680_form_eleven (a w : ℕ) :
    ∃ x y z u : ℕ, 11 * a ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 ∧
      IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  simpa using sun1680_ray_form (α := 1) (β := 1) (γ := 3) (τ := 71) (by decide) a w

/-- First non-homogeneous parabolic surface `(1, 1, 420 * s^2 + s, w)` with root `840 * s + 1`. -/
theorem sun1680_parabola_one (s w : ℕ) :
    ∃ x y z u : ℕ, 2 + (420 * s ^ 2 + s) ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 ∧
      IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  refine ⟨1, 1, 420 * s ^ 2 + s, w, by ring, ⟨840 * s + 1, by ring⟩⟩

/-- Second non-homogeneous parabolic surface `(1, 1, 420 * s^2 + 41 * s + 1, w)` with root `840 * s + 41`. -/
theorem sun1680_parabola_fortyone (s w : ℕ) :
    ∃ x y z u : ℕ, 2 + (420 * s ^ 2 + 41 * s + 1) ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + u ^ 2 ∧
      IsSquare (x ^ 4 + 1680 * y ^ 3 * z) := by
  refine ⟨1, 1, 420 * s ^ 2 + 41 * s + 1, w, by ring, ⟨840 * s + 41, by ring⟩⟩

/-! ### Section 4: Second-Level Reduction of `OMA.R_mo_302507_R1.H2` -/

/-- Certified `4`-free prefix `1 ≤ m ≤ 8192` (`45.5×` beyond `180`, lifting via `4^k * m` to `∞`). -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 8192 → m % 4 ≠ 0 →
    ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)

/-- Doubly-sieved `4`-free non-three-square residual core (`m > 8192`) outside the proved algebraic sheets. -/
def H2 : Prop :=
  ∀ m : ℕ, 8192 < m → m % 4 ≠ 0 →
    (∀ a b c : ℕ, m ≠ a ^ 2 + b ^ 2 + c ^ 2) →
    (∀ a w : ℕ, m ≠ 3 * a ^ 2 + w ^ 2) →
    (∀ a w : ℕ, m ≠ 11 * a ^ 2 + w ^ 2) →
    (∀ s w : ℕ, m ≠ 2 + (420 * s ^ 2 + s) ^ 2 + w ^ 2) →
    (∀ s w : ℕ, m ≠ 2 + (420 * s ^ 2 + 41 * s + 1) ^ 2 + w ^ 2) →
    ∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + 1680 * y ^ 3 * z)

theorem main : H1 → H2 → OMA.R_mo_302507_R1.H2 := by
  intro h1 h2 n hn180
  obtain ⟨k, m, hnm, hm1, hm4⟩ := nat_four_adic_decomp n (by omega)
  rw [hnm]
  apply sun1680_mul_four_pow k m
  by_cases hle : m ≤ 8192
  · exact h1 m hm1 hle hm4
  · by_cases h3 : ∃ a b c : ℕ, m = a ^ 2 + b ^ 2 + c ^ 2
    · rcases h3 with ⟨a, b, c, habc⟩
      exact sun1680_of_three_squares habc
    · by_cases hf3 : ∃ a w : ℕ, m = 3 * a ^ 2 + w ^ 2
      · rcases hf3 with ⟨a, w, rfl⟩
        exact sun1680_form_three a w
      · by_cases hf11 : ∃ a w : ℕ, m = 11 * a ^ 2 + w ^ 2
        · rcases hf11 with ⟨a, w, rfl⟩
          exact sun1680_form_eleven a w
        · by_cases hp1 : ∃ s w : ℕ, m = 2 + (420 * s ^ 2 + s) ^ 2 + w ^ 2
          · rcases hp1 with ⟨s, w, rfl⟩
            exact sun1680_parabola_one s w
          · by_cases hp41 : ∃ s w : ℕ, m = 2 + (420 * s ^ 2 + 41 * s + 1) ^ 2 + w ^ 2
            · rcases hp41 with ⟨s, w, rfl⟩
              exact sun1680_parabola_fortyone s w
            · push_neg at h3 hf3 hf11 hp1 hp41
              exact h2 m (by omega) hm4 h3 hf3 hf11 hp1 hp41

end OMA.R_mo_302507_R1_H2_R1
