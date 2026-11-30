import OMAReductions.R_oeis_a063535_R2
import Mathlib

/-! If b ^ 2 < a * c for natural numbers then a + c > 2 * b, since (a + c) ^ 2 ≥ 4 * a * c. -/

theorem A063535Fwd :
    {q : ℕ | ∃ k : ℕ, q = Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (k + 1) ^ 2 < Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k + 2)} ⊆
    {q : ℕ | ∃ k : ℕ, q = Nat.nth Nat.Prime k ∧
      (0 : ℤ) < (Nat.nth Nat.Prime (k + 2) : ℤ) - 2 * (Nat.nth Nat.Prime (k + 1) : ℤ)
        + (Nat.nth Nat.Prime k : ℤ)} := by
  rintro q ⟨k, rfl, h⟩
  refine ⟨k, rfl, ?_⟩
  have h' : ((Nat.nth Nat.Prime (k + 1) : ℤ)) ^ 2 <
      (Nat.nth Nat.Prime k : ℤ) * (Nat.nth Nat.Prime (k + 2) : ℤ) := by exact_mod_cast h
  have ha : (0 : ℤ) ≤ (Nat.nth Nat.Prime k : ℤ) := Int.natCast_nonneg _
  have hb : (0 : ℤ) ≤ (Nat.nth Nat.Prime (k + 1) : ℤ) := Int.natCast_nonneg _
  have hc : (0 : ℤ) ≤ (Nat.nth Nat.Prime (k + 2) : ℤ) := Int.natCast_nonneg _
  by_contra hneg
  have h1 : (Nat.nth Nat.Prime k : ℤ) + (Nat.nth Nat.Prime (k + 2) : ℤ) ≤
      2 * (Nat.nth Nat.Prime (k + 1) : ℤ) := by linarith
  nlinarith [mul_self_le_mul_self (add_nonneg ha hc) h1,
    sq_nonneg ((Nat.nth Nat.Prime k : ℤ) - (Nat.nth Nat.Prime (k + 2) : ℤ))]

theorem OMA.solution : OMA.R_oeis_a063535_R2.H1 := A063535Fwd
