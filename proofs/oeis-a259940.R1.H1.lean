import OMAReductions.R_oeis_a259940_R1
-- Step oeis-a259940.R1.H1: hypothesis H1 of reduction oeis-a259940.R1
-- Credit: @muhuuh

/-!
A finite check. An odd `a > 1` has `a ^ 2 + 1` even and larger than 2, so not prime. For
`a = 2m ≤ 300` either `a ^ 2 + 1` is composite or an explicit decomposition `a = b + c` with
`b ^ 2 + 1` and `c ^ 2 + 1` prime is given (all primality facts by `norm_num`).
-/

theorem OMA.solution : OMA.R_oeis_a259940_R1.H1 := by
  intro a ha hA h1
  simp only [OMA.S_oeis_a259940.InA] at *
  rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m ≤ 150 := by omega
    interval_cases m
    · omega
    · exact ⟨1, 1, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 4, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 6, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 10, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 14, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 16, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 20, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 24, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨10, 26, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 36, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨14, 40, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 54, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨10, 56, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨20, 54, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨10, 74, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨6, 84, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 90, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨16, 94, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨6, 110, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 116, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 120, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 124, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 126, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 130, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨16, 130, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 146, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨6, 150, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 156, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨10, 160, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨6, 170, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 176, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 180, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨20, 184, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, 204, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 206, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨14, 210, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨6, 224, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨6, 230, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 236, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨10, 240, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨6, 250, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 256, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 260, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨6, 264, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨10, 270, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact ⟨4, 280, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact absurd hA (by norm_num)
    · exact ⟨16, 284, by norm_num, by norm_num, by norm_num⟩
  · exfalso
    have h2 : 2 ∣ (2 * m + 1) ^ 2 + 1 := by
      have : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by ring
      rw [this]
      exact dvd_mul_right 2 _
    have h := (Nat.Prime.eq_one_or_self_of_dvd hA 2 h2)
    have hb : 2 < (2 * m + 1) ^ 2 + 1 := by nlinarith
    generalize (2 * m + 1) ^ 2 + 1 = N at h hb
    omega
