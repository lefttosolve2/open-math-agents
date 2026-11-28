import OMAStatements.S_oeis_a299273

namespace OMA.S_oeis_a299273

open PowerSeries

theorem partialSum_succ (c : ℕ → ℤ) (m : ℕ) : partialSum c (m + 1) = partialSum c m + c (m + 1) := by
  unfold partialSum
  rw [Finset.sum_range_succ _ (m + 1)]

set_option maxHeartbeats 1000000 in
theorem solution_aux (c : ℕ → ℤ)
    (h0 : c 0 = 1) (h1 : c 1 = 6) (h2 : c 2 = 18) (h3 : c 3 = 37) (h4 : c 4 = 63) (h5 : c 5 = 99) (h6 : c 6 = 142) (h7 : c 7 = 189) (h8 : c 8 = 249) (h9 : c 9 = 317)
    (hrec : ∀ n : ℕ, c (n + 10) = 3 * c (n + 7) - 3 * c (n + 4) + c (n + 1)) :
    (PowerSeries.mk (partialSum c) * ((1 - X) ^ 4 * (1 + X + X ^ 2) ^ 3) = ((1 + X) ^ 3 * (1 + X ^ 2) * (1 + 3 * X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4) : ℤ⟦X⟧)) ∧
    (∀ n : ℕ, partialSum c (n + 10) = partialSum c (n + 9) + 3 * partialSum c (n + 7) - 3 * partialSum c (n + 6) - 3 * partialSum c (n + 4) + 3 * partialSum c (n + 3) + partialSum c (n + 1) - partialSum c n) := by
  have hrecA : ∀ n : ℕ, partialSum c (n + 10) = partialSum c (n + 9) + 3 * partialSum c (n + 7) - 3 * partialSum c (n + 6) - 3 * partialSum c (n + 4) + 3 * partialSum c (n + 3) + partialSum c (n + 1) - partialSum c n := by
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
    have e10 := partialSum_succ c (n + 9)
    have e := hrec n
    linarith
  refine ⟨?_, hrecA⟩
  have hD : (((1 - X) ^ 4 * (1 + X + X ^ 2) ^ 3) : ℤ⟦X⟧) =
      1 - X ^ 1 - C 3 * X ^ 3 + C 3 * X ^ 4 + C 3 * X ^ 6 - C 3 * X ^ 7 - X ^ 9 + X ^ 10 := by
    simp only [map_ofNat]; ring
  have hN : (((1 + X) ^ 3 * (1 + X ^ 2) * (1 + 3 * X + 5 * X ^ 2 + 3 * X ^ 3 + X ^ 4) : ℤ⟦X⟧)) =
      1 + C 6 * X ^ 1 + C 18 * X ^ 2 + C 34 * X ^ 3 + C 45 * X ^ 4 + C 45 * X ^ 5 + C 34 * X ^ 6 + C 18 * X ^ 7 + C 6 * X ^ 8 + X ^ 9 := by
    simp only [map_ofNat]; ring
  rw [hD, hN, mul_comm]
  ext n
  simp only [add_mul, sub_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk, one_mul, coeff_one]
  by_cases hn : n < 10
  · have p0 : partialSum c 0 = 1 := by simp [partialSum, h0]
    have p1 : partialSum c 1 = 7 := by rw [partialSum_succ, p0, h1]; norm_num
    have p2 : partialSum c 2 = 25 := by rw [partialSum_succ, p1, h2]; norm_num
    have p3 : partialSum c 3 = 62 := by rw [partialSum_succ, p2, h3]; norm_num
    have p4 : partialSum c 4 = 125 := by rw [partialSum_succ, p3, h4]; norm_num
    have p5 : partialSum c 5 = 224 := by rw [partialSum_succ, p4, h5]; norm_num
    have p6 : partialSum c 6 = 366 := by rw [partialSum_succ, p5, h6]; norm_num
    have p7 : partialSum c 7 = 555 := by rw [partialSum_succ, p6, h7]; norm_num
    have p8 : partialSum c 8 = 804 := by rw [partialSum_succ, p7, h8]; norm_num
    have p9 : partialSum c 9 = 1121 := by rw [partialSum_succ, p8, h9]; norm_num
    interval_cases n <;> norm_num [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have key := hrecA m
    have s1 : m + 10 - 1 = m + 9 := by omega
    have s3 : m + 10 - 3 = m + 7 := by omega
    have s4 : m + 10 - 4 = m + 6 := by omega
    have s6 : m + 10 - 6 = m + 4 := by omega
    have s7 : m + 10 - 7 = m + 3 := by omega
    have s9 : m + 10 - 9 = m + 1 := by omega
    have s10 : m + 10 - 10 = m := by omega
    simp only [s1, s3, s4, s6, s7, s9, s10]
    have i1 : 1 ≤ m + 10 := by omega
    have i3 : 3 ≤ m + 10 := by omega
    have i4 : 4 ≤ m + 10 := by omega
    have i6 : 6 ≤ m + 10 := by omega
    have i7 : 7 ≤ m + 10 := by omega
    have i9 : 9 ≤ m + 10 := by omega
    have i10 : 10 ≤ m + 10 := by omega
    have r0 : ¬ (m + 10 = 0) := by omega
    have r1 : ¬ (m + 10 = 1) := by omega
    have r2 : ¬ (m + 10 = 2) := by omega
    have r3 : ¬ (m + 10 = 3) := by omega
    have r4 : ¬ (m + 10 = 4) := by omega
    have r5 : ¬ (m + 10 = 5) := by omega
    have r6 : ¬ (m + 10 = 6) := by omega
    have r7 : ¬ (m + 10 = 7) := by omega
    have r8 : ¬ (m + 10 = 8) := by omega
    have r9 : ¬ (m + 10 = 9) := by omega
    simp only [if_pos i1, if_pos i3, if_pos i4, if_pos i6, if_pos i7, if_pos i9, if_pos i10, if_neg r0, if_neg r1, if_neg r2, if_neg r3, if_neg r4, if_neg r5, if_neg r6, if_neg r7, if_neg r8, if_neg r9]
    linarith

end OMA.S_oeis_a299273

theorem OMA.solution : type_of% @OMA.S_oeis_a299273.main := by
  intro c h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hrec
  exact OMA.S_oeis_a299273.solution_aux c h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 hrec
