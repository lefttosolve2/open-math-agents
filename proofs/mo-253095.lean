import OMAStatements.S_mo_253095

theorem OMA.solution : type_of% @OMA.S_mo_253095.main := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · refine ⟨fun i j => (![![(0 : Fin 2), 1], ![1, 0]]) i j,
      fun i j => (![![(1 : ℤ), 1], ![-1, 1]]) i j, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro x i k
      fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_two] <;> ring
  · refine ⟨fun i j => (![
        ![(0 : Fin 4), 1, 2, 3],
        ![1, 0, 3, 2],
        ![2, 3, 0, 1],
        ![3, 2, 1, 0]]) i j,
      fun i j => (![
        ![(1 : ℤ), 1, 1, 1],
        ![-1, 1, -1, 1],
        ![-1, 1, 1, -1],
        ![-1, -1, 1, 1]]) i j, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro x i k
      fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_four] <;> ring
  · refine ⟨fun i j => (![
        ![(0 : Fin 8), 1, 2, 3, 4, 5, 6, 7],
        ![1, 0, 3, 2, 5, 4, 7, 6],
        ![2, 3, 0, 1, 6, 7, 4, 5],
        ![3, 2, 1, 0, 7, 6, 5, 4],
        ![4, 5, 6, 7, 0, 1, 2, 3],
        ![5, 4, 7, 6, 1, 0, 3, 2],
        ![6, 7, 4, 5, 2, 3, 0, 1],
        ![7, 6, 5, 4, 3, 2, 1, 0]]) i j,
      fun i j => (![
        ![(1 : ℤ), -1, -1, -1, -1, -1, -1, -1],
        ![1, 1, -1, 1, -1, 1, 1, -1],
        ![1, 1, 1, -1, -1, -1, 1, 1],
        ![1, -1, 1, 1, -1, 1, -1, 1],
        ![1, 1, 1, 1, 1, -1, -1, -1],
        ![1, -1, 1, -1, 1, 1, 1, -1],
        ![1, -1, -1, 1, 1, -1, 1, 1],
        ![1, 1, -1, -1, 1, 1, -1, 1]]) i j, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro x i k
      fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_eight] <;> ring
