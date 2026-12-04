import OMAReductions.R_oeis_a293657_R1

open OMA.S_oeis_a293657

open OMA.S_oeis_a293657 in
theorem OMA.aux_c4 : 1013 ∈ {n : ℕ | IsCircularPrime n ∧ ¬ HasEqualDigits n} := by
  have hd : Nat.digits 4 1013 = [1, 1, 3, 3, 3] := by norm_num
  refine ⟨?_, ?_⟩
  · intro k
    rw [hd, ← List.rotate_mod]
    have hk : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
    show (Nat.ofDigits 4 (([1, 1, 3, 3, 3] : List ℕ).rotate (k % 5))).Prime
    interval_cases (k % 5)
    · rw [show ([1, 1, 3, 3, 3] : List ℕ).rotate 0 = [1, 1, 3, 3, 3] by decide]; norm_num [Nat.ofDigits]
    · rw [show ([1, 1, 3, 3, 3] : List ℕ).rotate 1 = [1, 3, 3, 3, 1] by decide]; norm_num [Nat.ofDigits]
    · rw [show ([1, 1, 3, 3, 3] : List ℕ).rotate 2 = [3, 3, 3, 1, 1] by decide]; norm_num [Nat.ofDigits]
    · rw [show ([1, 1, 3, 3, 3] : List ℕ).rotate 3 = [3, 3, 1, 1, 3] by decide]; norm_num [Nat.ofDigits]
    · rw [show ([1, 1, 3, 3, 3] : List ℕ).rotate 4 = [3, 1, 1, 3, 3] by decide]; norm_num [Nat.ofDigits]
  · intro h
    have := h 1 (by rw [hd]; simp) 3 (by rw [hd]; simp)
    omega

theorem OMA.solution : OMA.R_oeis_a293657_R1.H1 := OMA.aux_c4
