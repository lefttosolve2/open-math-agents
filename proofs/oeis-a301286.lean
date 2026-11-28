import OMAStatements.S_oeis_a301286

namespace OMA.S_oeis_a301286

open PowerSeries

theorem partialSum_succ (c : ℕ → ℤ) (m : ℕ) : partialSum c (m + 1) = partialSum c m + c (m + 1) := by
  unfold partialSum
  rw [Finset.sum_range_succ _ (m + 1)]

set_option maxHeartbeats 1000000 in
theorem solution_aux (c : ℕ → ℤ)
    (h0 : c 0 = 1) (h1 : c 1 = 3) (h2 : c 2 = 6) (h3 : c 3 = 10) (h4 : c 4 = 12) (h5 : c 5 = 14) (h6 : c 6 = 20) (h7 : c 7 = 23) (h8 : c 8 = 22)
    (hrec : ∀ n : ℕ, c (n + 9) = c (n + 8) - 2 * c (n + 7) + 3 * c (n + 6) - 2 * c (n + 5) + 3 * c (n + 4) - 2 * c (n + 3) + c (n + 2) - c (n + 1)) :
    (PowerSeries.mk (partialSum c) * ((1 - X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2)) = (1 + 2 * X + 5 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 7 * X ^ 5 + 5 * X ^ 6 + 2 * X ^ 7 + X ^ 8 : ℤ⟦X⟧)) ∧
    (∀ n : ℕ, partialSum c (n + 9) = 2 * partialSum c (n + 8) - 3 * partialSum c (n + 7) + 5 * partialSum c (n + 6) - 5 * partialSum c (n + 5) + 5 * partialSum c (n + 4) - 5 * partialSum c (n + 3) + 3 * partialSum c (n + 2) - 2 * partialSum c (n + 1) + partialSum c n) := by
  have hrecA : ∀ n : ℕ, partialSum c (n + 9) = 2 * partialSum c (n + 8) - 3 * partialSum c (n + 7) + 5 * partialSum c (n + 6) - 5 * partialSum c (n + 5) + 5 * partialSum c (n + 4) - 5 * partialSum c (n + 3) + 3 * partialSum c (n + 2) - 2 * partialSum c (n + 1) + partialSum c n := by
    intro n
    have e1 := partialSum_succ c n
    have e2 := partialSum_succ c (n + 1)
    have e3 := partialSum_succ c (n + 2)
    have e4 := partialSum_succ c (n + 3)
    have e5 := partialSum_succ c (n + 4)
    have e6 := partialSum_succ c (n + 5)
    have e7 := partialSum_succ c (n + 6)
    have e8 := partialSum_succ c (n + 7)
    have e9 := partialSum_succ c (n + 8)
    have e := hrec n
    linarith
  refine ⟨?_, hrecA⟩
  have hD : (((1 - X) ^ 3 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2)) : ℤ⟦X⟧) =
      1 - C 2 * X ^ 1 + C 3 * X ^ 2 - C 5 * X ^ 3 + C 5 * X ^ 4 - C 5 * X ^ 5 + C 5 * X ^ 6 - C 3 * X ^ 7 + C 2 * X ^ 8 - X ^ 9 := by
    simp only [map_ofNat]; ring
  have hN : ((1 + 2 * X + 5 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 7 * X ^ 5 + 5 * X ^ 6 + 2 * X ^ 7 + X ^ 8 : ℤ⟦X⟧)) =
      1 + C 2 * X ^ 1 + C 5 * X ^ 2 + C 7 * X ^ 3 + C 7 * X ^ 4 + C 7 * X ^ 5 + C 5 * X ^ 6 + C 2 * X ^ 7 + X ^ 8 := by
    simp only [map_ofNat]; ring
  rw [hD, hN, mul_comm]
  ext n
  simp only [add_mul, sub_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk, one_mul, coeff_one]
  by_cases hn : n < 9
  · have p0 : partialSum c 0 = 1 := by simp [partialSum, h0]
    have p1 : partialSum c 1 = 4 := by rw [partialSum_succ, p0, h1]; norm_num
    have p2 : partialSum c 2 = 10 := by rw [partialSum_succ, p1, h2]; norm_num
    have p3 : partialSum c 3 = 20 := by rw [partialSum_succ, p2, h3]; norm_num
    have p4 : partialSum c 4 = 32 := by rw [partialSum_succ, p3, h4]; norm_num
    have p5 : partialSum c 5 = 46 := by rw [partialSum_succ, p4, h5]; norm_num
    have p6 : partialSum c 6 = 66 := by rw [partialSum_succ, p5, h6]; norm_num
    have p7 : partialSum c 7 = 89 := by rw [partialSum_succ, p6, h7]; norm_num
    have p8 : partialSum c 8 = 111 := by rw [partialSum_succ, p7, h8]; norm_num
    interval_cases n <;> norm_num [p0, p1, p2, p3, p4, p5, p6, p7, p8]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have key := hrecA m
    have s1 : m + 9 - 1 = m + 8 := by omega
    have s2 : m + 9 - 2 = m + 7 := by omega
    have s3 : m + 9 - 3 = m + 6 := by omega
    have s4 : m + 9 - 4 = m + 5 := by omega
    have s5 : m + 9 - 5 = m + 4 := by omega
    have s6 : m + 9 - 6 = m + 3 := by omega
    have s7 : m + 9 - 7 = m + 2 := by omega
    have s8 : m + 9 - 8 = m + 1 := by omega
    have s9 : m + 9 - 9 = m := by omega
    simp only [s1, s2, s3, s4, s5, s6, s7, s8, s9]
    have i1 : 1 ≤ m + 9 := by omega
    have i2 : 2 ≤ m + 9 := by omega
    have i3 : 3 ≤ m + 9 := by omega
    have i4 : 4 ≤ m + 9 := by omega
    have i5 : 5 ≤ m + 9 := by omega
    have i6 : 6 ≤ m + 9 := by omega
    have i7 : 7 ≤ m + 9 := by omega
    have i8 : 8 ≤ m + 9 := by omega
    have i9 : 9 ≤ m + 9 := by omega
    have r0 : ¬ (m + 9 = 0) := by omega
    have r1 : ¬ (m + 9 = 1) := by omega
    have r2 : ¬ (m + 9 = 2) := by omega
    have r3 : ¬ (m + 9 = 3) := by omega
    have r4 : ¬ (m + 9 = 4) := by omega
    have r5 : ¬ (m + 9 = 5) := by omega
    have r6 : ¬ (m + 9 = 6) := by omega
    have r7 : ¬ (m + 9 = 7) := by omega
    have r8 : ¬ (m + 9 = 8) := by omega
    simp only [if_pos i1, if_pos i2, if_pos i3, if_pos i4, if_pos i5, if_pos i6, if_pos i7, if_pos i8, if_pos i9, if_neg r0, if_neg r1, if_neg r2, if_neg r3, if_neg r4, if_neg r5, if_neg r6, if_neg r7, if_neg r8]
    linarith

end OMA.S_oeis_a301286

theorem OMA.solution : type_of% @OMA.S_oeis_a301286.main := by
  intro c h0 h1 h2 h3 h4 h5 h6 h7 h8 hrec
  exact OMA.S_oeis_a301286.solution_aux c h0 h1 h2 h3 h4 h5 h6 h7 h8 hrec
