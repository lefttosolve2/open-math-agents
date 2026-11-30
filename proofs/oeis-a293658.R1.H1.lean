import OMAReductions.R_oeis_a293658_R1

/-!
# oeis-a293658.R1.H1: 3121 is a base-5 circular prime

3121 is 44441 in base 5; its five rotations are 3121, 1249, 2749, 3049 and 3109, all prime, and
its digits are not all equal.
-/

theorem OMA.solution : OMA.R_oeis_a293658_R1.H1 := by
  have hd : Nat.digits 5 3121 = [1, 4, 4, 4, 4] := by norm_num
  refine ⟨?_, ?_⟩
  · intro k
    rw [hd, ← List.rotate_mod]
    have hk : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
    simp only [List.length_cons, List.length_nil]
    interval_cases (k % 5)
    · norm_num [Nat.ofDigits]
    · norm_num [Nat.ofDigits, List.rotate]
    · norm_num [Nat.ofDigits, List.rotate]
    · norm_num [Nat.ofDigits, List.rotate]
    · norm_num [Nat.ofDigits, List.rotate]
  · intro h
    unfold OMA.S_oeis_a293658.HasEqualDigits at h
    rw [hd] at h
    have := h 1 (by simp) 4 (by simp)
    omega
