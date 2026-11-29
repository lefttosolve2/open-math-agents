import OMAStatements.S_oeis_a006186

namespace OMA_A006186_Proof

open OMA.S_oeis_a006186 PowerSeries

theorem refute : ¬ (type_of% @main) := by
  intro h
  set b : ℕ → ℤ := fun n => (a006186 (n + 4) : ℤ) with hb
  have e1 : ((X - 1) * (X ^ 2 - X - 1) : ℤ⟦X⟧) * mk b =
      X ^ 3 * mk b - C (2 : ℤ) * (X ^ 2 * mk b) + mk b := by
    simp only [map_ofNat]; ring
  have e2 : ((1 : ℤ⟦X⟧) + 5 * X + 6 * X ^ 2 + X ^ 3) =
      C (1 : ℤ) * X ^ 0 + C (5 : ℤ) * X ^ 1 + C (6 : ℤ) * X ^ 2 + C (1 : ℤ) * X ^ 3 := by
    simp only [map_ofNat, map_one, pow_zero, pow_one, one_mul, mul_one]
  have E : ∀ n, coeff n (X ^ 3 * mk b - C (2 : ℤ) * (X ^ 2 * mk b) + mk b : ℤ⟦X⟧) =
      coeff n (C (1 : ℤ) * X ^ 0 + C (5 : ℤ) * X ^ 1 + C (6 : ℤ) * X ^ 2 + C (1 : ℤ) * X ^ 3) := by
    intro n; rw [← e1, ← e2]; exact congrArg (coeff n) h
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk] at E
  have h0 := E 0; have h1 := E 1; have h2 := E 2; have h3 := E 3; have h4 := E 4
  have h5 := E 5; have h6 := E 6; have h7 := E 7; have h8 := E 8; have h9 := E 9
  have h10 := E 10; have h11 := E 11; have h12 := E 12; have h13 := E 13; have h14 := E 14
  have h15 := E 15; have h16 := E 16
  norm_num [coeff_X, coeff_X_pow] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have hpos : 0 ≤ b 16 := by simp only [hb]; positivity
  linarith


end OMA_A006186_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006186.main) := OMA_A006186_Proof.refute
