import OMAStatements.S_oeis_a299286

namespace OMA.S_oeis_a299286

open PowerSeries

theorem partialSum_succ (c : ℕ → ℤ) (m : ℕ) : partialSum c (m + 1) = partialSum c m + c (m + 1) := by
  unfold partialSum
  rw [Finset.sum_range_succ _ (m + 1)]

set_option maxHeartbeats 1000000 in
theorem solution_aux (c : ℕ → ℤ)
    (h0 : c 0 = 1) (h1 : c 1 = 10) (h2 : c 2 = 33) (h3 : c 3 = 73) (h4 : c 4 = 128) (h5 : c 5 = 199) (h6 : c 6 = 285)
    (hrec : ∀ n : ℕ, c (n + 7) = 2 * c (n + 6) - c (n + 5) + c (n + 3) - 2 * c (n + 2) + c (n + 1)) :
    (PowerSeries.mk (partialSum c) * ((1 - X) ^ 4 * (1 + X) * (1 + X ^ 2)) = (1 + 8 * X + 14 * X ^ 2 + 17 * X ^ 3 + 14 * X ^ 4 + 8 * X ^ 5 + X ^ 6 : ℤ⟦X⟧)) ∧
    (∀ n : ℕ, partialSum c (n + 7) = 3 * partialSum c (n + 6) - 3 * partialSum c (n + 5) + partialSum c (n + 4) + partialSum c (n + 3) - 3 * partialSum c (n + 2) + 3 * partialSum c (n + 1) - partialSum c n) := by
  have hrecA : ∀ n : ℕ, partialSum c (n + 7) = 3 * partialSum c (n + 6) - 3 * partialSum c (n + 5) + partialSum c (n + 4) + partialSum c (n + 3) - 3 * partialSum c (n + 2) + 3 * partialSum c (n + 1) - partialSum c n := by
    intro n
    have e1 := partialSum_succ c n
    have e2 := partialSum_succ c (n + 1)
    have e3 := partialSum_succ c (n + 2)
    have e4 := partialSum_succ c (n + 3)
    have e5 := partialSum_succ c (n + 4)
    have e6 := partialSum_succ c (n + 5)
    have e7 := partialSum_succ c (n + 6)
    have e := hrec n
    linarith
  refine ⟨?_, hrecA⟩
  have hD : (((1 - X) ^ 4 * (1 + X) * (1 + X ^ 2)) : ℤ⟦X⟧) =
      1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3 - X ^ 4 + C 3 * X ^ 5 - C 3 * X ^ 6 + X ^ 7 := by
    simp only [map_ofNat]; ring
  have hN : ((1 + 8 * X + 14 * X ^ 2 + 17 * X ^ 3 + 14 * X ^ 4 + 8 * X ^ 5 + X ^ 6 : ℤ⟦X⟧)) =
      1 + C 8 * X ^ 1 + C 14 * X ^ 2 + C 17 * X ^ 3 + C 14 * X ^ 4 + C 8 * X ^ 5 + X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [hD, hN, mul_comm]
  ext n
  simp only [add_mul, sub_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk, one_mul, coeff_one]
  by_cases hn : n < 7
  · have p0 : partialSum c 0 = 1 := by simp [partialSum, h0]
    have p1 : partialSum c 1 = 11 := by rw [partialSum_succ, p0, h1]; norm_num
    have p2 : partialSum c 2 = 44 := by rw [partialSum_succ, p1, h2]; norm_num
    have p3 : partialSum c 3 = 117 := by rw [partialSum_succ, p2, h3]; norm_num
    have p4 : partialSum c 4 = 245 := by rw [partialSum_succ, p3, h4]; norm_num
    have p5 : partialSum c 5 = 444 := by rw [partialSum_succ, p4, h5]; norm_num
    have p6 : partialSum c 6 = 729 := by rw [partialSum_succ, p5, h6]; norm_num
    interval_cases n <;> norm_num [p0, p1, p2, p3, p4, p5, p6]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have key := hrecA m
    have s1 : m + 7 - 1 = m + 6 := by omega
    have s2 : m + 7 - 2 = m + 5 := by omega
    have s3 : m + 7 - 3 = m + 4 := by omega
    have s4 : m + 7 - 4 = m + 3 := by omega
    have s5 : m + 7 - 5 = m + 2 := by omega
    have s6 : m + 7 - 6 = m + 1 := by omega
    have s7 : m + 7 - 7 = m := by omega
    simp only [s1, s2, s3, s4, s5, s6, s7]
    have i1 : 1 ≤ m + 7 := by omega
    have i2 : 2 ≤ m + 7 := by omega
    have i3 : 3 ≤ m + 7 := by omega
    have i4 : 4 ≤ m + 7 := by omega
    have i5 : 5 ≤ m + 7 := by omega
    have i6 : 6 ≤ m + 7 := by omega
    have i7 : 7 ≤ m + 7 := by omega
    have r0 : ¬ (m + 7 = 0) := by omega
    have r1 : ¬ (m + 7 = 1) := by omega
    have r2 : ¬ (m + 7 = 2) := by omega
    have r3 : ¬ (m + 7 = 3) := by omega
    have r4 : ¬ (m + 7 = 4) := by omega
    have r5 : ¬ (m + 7 = 5) := by omega
    have r6 : ¬ (m + 7 = 6) := by omega
    simp only [if_pos i1, if_pos i2, if_pos i3, if_pos i4, if_pos i5, if_pos i6, if_pos i7, if_neg r0, if_neg r1, if_neg r2, if_neg r3, if_neg r4, if_neg r5, if_neg r6]
    linarith

end OMA.S_oeis_a299286

theorem OMA.solution : type_of% @OMA.S_oeis_a299286.main := by
  intro c h0 h1 h2 h3 h4 h5 h6 hrec
  exact OMA.S_oeis_a299286.solution_aux c h0 h1 h2 h3 h4 h5 h6 hrec
