import OMAStatements.S_mo_230335
import Mathlib

/-!
# Proof for mo-230335: Coefficient-size bound for integer polynomial multiplication

By `Polynomial.coeff_mul`, `(P * Q).coeff m` is the sum over `Finset.HasAntidiagonal.antidiagonal m`
of `P.coeff p.1 * Q.coeff p.2`. Bounding each term in absolute value by `A * B` via
`abs_mul` and counting `Finset.Nat.card_antidiagonal` yields `|(P * Q).coeff m| ≤ (m + 1) * A * B`.
-/

open OMA.S_mo_230335

/-- Proof of `OMA.S_mo_230335.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hP hQ
  rw [Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, |P.coeff i.1 * Q.coeff i.2|
      ≤ ∑ _i ∈ Finset.HasAntidiagonal.antidiagonal m, A * B :=
        Finset.sum_le_sum fun p _ =>
          (abs_mul _ _).le.trans (mul_le_mul (hP p.1) (hQ p.2) (abs_nonneg _) hA)
    _ = ((m + 1 : ℕ) : ℤ) * A * B := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      congr 2
      have hcard : (Finset.HasAntidiagonal.antidiagonal m).card = (Finset.range (m + 1)).card := by
        refine Finset.card_bij (fun p _ => p.1)
          (fun p hp => by
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            rw [Finset.mem_range]
            omega)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
            ext <;> omega)
          (fun k hk => by
            rw [Finset.mem_range] at hk
            refine ⟨(k, m - k), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩)
      rw [hcard, Finset.card_range]
