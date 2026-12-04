import OMAReductions.R_oeis_a293659_R1

open OMA.S_oeis_a293659

open OMA.S_oeis_a293659 in
theorem OMA.aux_c6 : 211 ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n} := by
  have hd : Nat.digits 6 211 = [1, 5, 5] := by norm_num
  refine ⟨?_, ?_⟩
  · intro k
    rw [hd, ← List.rotate_mod]
    have hk : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
    show (Nat.ofDigits 6 (([1, 5, 5] : List ℕ).rotate (k % 3))).Prime
    interval_cases (k % 3)
    · rw [show ([1, 5, 5] : List ℕ).rotate 0 = [1, 5, 5] by decide]; norm_num [Nat.ofDigits]
    · rw [show ([1, 5, 5] : List ℕ).rotate 1 = [5, 5, 1] by decide]; norm_num [Nat.ofDigits]
    · rw [show ([1, 5, 5] : List ℕ).rotate 2 = [5, 1, 5] by decide]; norm_num [Nat.ofDigits]
  · intro h
    have := h 1 (by rw [hd]; simp) 5 (by rw [hd]; simp)
    omega

theorem OMA.solution : OMA.R_oeis_a293659_R1.H1 := OMA.aux_c6
