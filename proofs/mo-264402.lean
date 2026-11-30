import OMAStatements.S_mo_264402

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_264402.main := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 + 1 := ⟨m - 2, by omega⟩
  let A : ℕ := k ^ 4 + 4 * k ^ 3 + 2 * k + 2
  let B : ℕ := k ^ 4 + 7 * k ^ 3 + 9 * k ^ 2 + 8 * k + 2
  let C : ℕ := 6 * k + 3
  let a : Fin (k + 1 + 1) → ℕ := Fin.cons A (Fin.cons B (fun _ => C))
  refine ⟨a, ?_, 2, ?_⟩
  · intro i
    refine Fin.cases ?_ (Fin.cases ?_ ?_) i
    · simp only [a, Fin.cons_zero, A]
      positivity
    · simp only [a, Fin.cons_succ, Fin.cons_zero, B]
      positivity
    · intro j
      simp only [a, Fin.cons_succ, C]
      positivity
  · have hk : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hA : 0 < (A : ℚ) := by unfold A; positivity
    have hB : 0 < (B : ℚ) := by unfold B; positivity
    have hC : 0 < (C : ℚ) := by unfold C; positivity
    have hS : (∑ j, (a j : ℚ)) = (A : ℚ) + B + (k : ℚ) * C := by
      simp only [a, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hkC : 0 < (k : ℚ) * C := mul_pos hk hC
    have hdA : (A : ℚ) + B + (k : ℚ) * C - A ≠ 0 := by linarith
    have hdB : (A : ℚ) + B + (k : ℚ) * C - B ≠ 0 := by linarith
    have hdC : (A : ℚ) + B + (k : ℚ) * C - C ≠ 0 := by
      have h : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
    simp only [OMA.S_mo_264402.lhs, hS, a, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hdA, hdB, hdC]
    unfold A B C
    push_cast
    ring
