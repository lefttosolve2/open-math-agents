import OMAStatements.S_oeis_a135936
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Proof of OEIS A135936 Conjectures

We prove Thomas Baruchel's two closed-form identities for the Boubaker polynomial
coefficients `A135936(n, m)`:
1. `a135936 n m = (-1)^m * (C(n - m, m) - 3 * C(n - m - 1, m - 1))` (with the second
   term equal to `0` when `m = 0`), and
2. `a135936 n m = 4 * a115139 (n + 1) m - 3 * a132460 n m`.

The first identity is proved by strong induction on `n` using the Boubaker recurrence
`B_{k+3}(x) = x * B_{k+2}(x) - B_{k+1}(x)` and Pascal's identity `Nat.choose_succ_succ`.
The second follows directly by unfolding `a115139` and `a132460`.
-/

namespace OMA.S_oeis_a135936_proof

open OMA.S_oeis_a135936

private def F (n m : ℕ) : ℤ :=
  (-1 : ℤ) ^ m *
    ((Nat.choose (n - m) m : ℤ) - if m = 0 then 0 else 3 * (Nat.choose (n - m - 1) (m - 1) : ℤ))

private lemma boubaker_coeff_eq_zero_of_lt : ∀ r d : ℕ, r < d → (boubaker r).coeff d = 0
  | 0, d, h => by
    simp [boubaker, Polynomial.coeff_one, Nat.ne_of_gt h]
  | 1, d, h => by
    simp [boubaker, Polynomial.coeff_X, Nat.ne_of_lt h]
  | 2, d, h => by
    have h1 : d ≠ 2 := Nat.ne_of_gt h
    have h2 : d ≠ 0 := by omega
    simp [boubaker, Polynomial.coeff_X_pow, h1]
    rw [show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.coeff_C, if_neg h2]
  | r + 3, d, h => by
    simp only [boubaker, Polynomial.coeff_sub]
    have hX : (Polynomial.X * boubaker (r + 2)).coeff d = 0 := by
      cases d with
      | zero => exact Polynomial.coeff_X_mul_zero _
      | succ d' =>
        rw [Polynomial.coeff_X_mul]
        exact boubaker_coeff_eq_zero_of_lt (r + 2) d' (by omega)
    have h1 : (boubaker (r + 1)).coeff d = 0 :=
      boubaker_coeff_eq_zero_of_lt (r + 1) d (by omega)
    rw [hX, h1, sub_zero]

private lemma a135936_eq_F : ∀ n m : ℕ, 2 * m ≤ n → a135936 n m = F n m
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp [a135936, boubaker, F]
  | 1, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp [a135936, boubaker, F]
  | 2, m, hm => by
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · simp [a135936, boubaker, F, Polynomial.coeff_X_pow]
    · simp [a135936, boubaker, F, Polynomial.coeff_X_pow]
  | k + 3, 0, _ => by
    simp only [a135936, Nat.mul_zero, Nat.sub_zero, boubaker, Polynomial.coeff_sub,
      Polynomial.coeff_X_mul]
    rw [boubaker_coeff_eq_zero_of_lt (k + 1) (k + 3) (by omega), sub_zero]
    have ih := a135936_eq_F (k + 2) 0 (by omega)
    simp only [a135936, Nat.mul_zero, Nat.sub_zero, F, pow_zero, Nat.choose_zero_right,
      Nat.cast_one, ↓reduceIte, sub_zero, mul_one] at ih ⊢
    exact ih
  | k + 3, j + 1, hm => by
    by_cases h_eq : 2 * (j + 1) = k + 3
    · have hsub0 : k + 3 - 2 * (j + 1) = 0 := by omega
      have hsub1 : k + 1 - 2 * j = 0 := by omega
      simp only [a135936, hsub0, boubaker, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
        zero_sub]
      have ih := a135936_eq_F (k + 1) j (by omega)
      simp only [a135936, hsub1] at ih
      rw [ih]
      have hk1 : k + 3 - (j + 1) = j + 1 := by omega
      have hk3 : k + 1 - j = j := by omega
      have hj0 : j ≠ 0 := by omega
      simp only [F, hk1, hk3, Nat.choose_self, Nat.cast_one, Nat.add_sub_cancel,
        Nat.succ_ne_zero, ↓reduceIte, hj0, pow_succ]
      ring
    · have h_le : 2 * (j + 1) ≤ k + 2 := by omega
      have hsub_succ : k + 3 - 2 * (j + 1) = (k + 2 - 2 * (j + 1)) + 1 := by omega
      have hsub_eq : k + 3 - 2 * (j + 1) = k + 1 - 2 * j := by omega
      simp only [a135936, boubaker, Polynomial.coeff_sub]
      rw [hsub_succ, Polynomial.coeff_X_mul, ← hsub_succ, hsub_eq]
      have ih1 := a135936_eq_F (k + 2) (j + 1) h_le
      have ih2 := a135936_eq_F (k + 1) j (by omega)
      simp only [a135936] at ih1 ih2
      rw [ih1, ih2]
      have hc1 : Nat.choose (k + 3 - (j + 1)) (j + 1) =
          Nat.choose (k + 2 - (j + 1)) j + Nat.choose (k + 2 - (j + 1)) (j + 1) := by
        have h1 : k + 3 - (j + 1) = (k + 2 - (j + 1)) + 1 := by omega
        rw [h1, Nat.choose_succ_succ]
      have h_eq1 : k + 1 - j = k + 2 - (j + 1) := by omega
      cases j with
      | zero =>
        simp only [F, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_zero_right,
          Nat.cast_one, pow_zero] at hc1 ⊢
        rw [hc1]
        push_cast
        ring
      | succ i =>
        have hc2 : Nat.choose (k + 3 - (i + 1 + 1) - 1) (i + 1) =
            Nat.choose (k + 2 - (i + 1 + 1) - 1) i +
              Nat.choose (k + 2 - (i + 1 + 1) - 1) (i + 1) := by
          have h2 : k + 3 - (i + 1 + 1) - 1 = (k + 2 - (i + 1 + 1) - 1) + 1 := by omega
          rw [h2, Nat.choose_succ_succ]
        simp only [F, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
        rw [hc1, hc2, h_eq1]
        push_cast
        ring

end OMA.S_oeis_a135936_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a135936.main := by
  intro n m hm
  have hF := OMA.S_oeis_a135936_proof.a135936_eq_F n m hm
  refine ⟨hF, ?_⟩
  rw [hF]
  unfold OMA.S_oeis_a135936.a115139 OMA.S_oeis_a135936.a132460 OMA.S_oeis_a135936_proof.F
  simp only [Nat.add_sub_cancel]
  split_ifs <;> ring
