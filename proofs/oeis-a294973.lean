import OMAStatements.S_oeis_a294973

open OMA.S_oeis_a294973 PowerSeries

private lemma Q (m : ℕ) : (q (m + 8) : ℤ) = 254 * q (m + 4) - q m := by
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
    simp [q, tailCoeff, Nat.add_mod, h] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a294973.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using Q m
  · rw [show ((1 - 16 * X ^ 2 + X ^ 4) * (1 + 16 * X ^ 2 + X ^ 4) : ℤ⟦X⟧) = 1 - X ^ 4 * 254 + X ^ 8 by ring,
      show ((1 + 3 * X - X ^ 2) * (1 + 32 * X ^ 2 + X ^ 4) : ℤ⟦X⟧) =
        1 + X * 3 + X ^ 2 * 31 + X ^ 3 * 96 - X ^ 4 * 31 + X ^ 5 * 3 - X ^ 6 by ring]
    simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | m) <;>
      simp only [mul_sub, mul_add, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one, coeff_mk]
    all_goals try (norm_num [q, tailCoeff]; done)
    rw [show m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = m + 8 from rfl]; simp; linarith [Q m]
