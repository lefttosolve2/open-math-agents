import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1

/-!
# Proof of `PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.R1.H1`

Proves by contrapositive that if every natural number strictly greater than `343867` satisfies
`a(a+1)(a+2) + b(b+1)(b+2) + c(c+1)(c+2) + d(d+1)(d+2) = 6 * N` for some `a ≤ b ≤ c ≤ d`,
then every element of `PollocksConjecture.NotSumOfFourTetrahedral` is at most `343867`.
-/

private lemma six_mul_tetrahedral (n : ℕ) :
    6 * PollocksConjecture.tetrahedral n = n * (n + 1) * (n + 2) := by
  unfold PollocksConjecture.tetrahedral
  apply Nat.mul_div_cancel'
  induction n with
  | zero => exact dvd_zero 6
  | succ k ih =>
    have h2 : 2 ∣ (k + 1) * (k + 2) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + m + 1) * (m + 1), by ring⟩
      · exact ⟨(m + 1) * (2 * m + 3), by ring⟩
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := h2
    refine ⟨t + s, ?_⟩
    linarith [ht, hs]

theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1.H1 := by
  intro h N hN
  by_contra hle
  have hgt : 343867 < N := Nat.lt_of_not_ge hle
  obtain ⟨a, b, c, d, _, _, _, heq⟩ := h N hgt
  let f : Fin 4 → ℕ := ![a, b, c, d]
  have hne : N ≠ ∑ i : Fin 4, PollocksConjecture.tetrahedral (f i) := hN f
  apply hne
  rw [Fin.sum_univ_four]
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have ha := six_mul_tetrahedral a
  have hb := six_mul_tetrahedral b
  have hc := six_mul_tetrahedral c
  have hd := six_mul_tetrahedral d
  omega
