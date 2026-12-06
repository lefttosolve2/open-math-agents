import OMAReductions.R_oeis_a097977_R1

-- Step oeis-a097977.R1.H1
/-! Explicit witnesses (the least ones): `2 + 1 = 3`, `13 + 2 = 3·5`, `67 + 3 = 2·5·7`, `1151 + 4 = 3·5·7·11`,
`9277 + 5 = 2·3·7·13·17`, `1616609 + 6 = 5·7·11·13·17·19`. Primality by `norm_num`; the factorizations by
Mathlib's `Nat.primeFactorsList` simproc. -/

theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 := by
  intro n h1 h6
  interval_cases n
  · refine ⟨2, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
      simp [Nat.primeFactorsList_ofNat]
    · rw [Nat.primeFactors]
      simp [Nat.primeFactorsList_ofNat]
  · refine ⟨13, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
      simp [Nat.primeFactorsList_ofNat]
    · rw [Nat.primeFactors]
      simp [Nat.primeFactorsList_ofNat]
  · refine ⟨67, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
      simp [Nat.primeFactorsList_ofNat]
    · rw [Nat.primeFactors]
      simp [Nat.primeFactorsList_ofNat]
  · refine ⟨1151, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
      simp [Nat.primeFactorsList_ofNat]
    · rw [Nat.primeFactors]
      simp [Nat.primeFactorsList_ofNat]
  · refine ⟨9277, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
      simp [Nat.primeFactorsList_ofNat]
    · rw [Nat.primeFactors]
      simp [Nat.primeFactorsList_ofNat]
  · refine ⟨1616609, by norm_num, ?_, ?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
      simp [Nat.primeFactorsList_ofNat]
    · rw [Nat.primeFactors]
      simp [Nat.primeFactorsList_ofNat]
