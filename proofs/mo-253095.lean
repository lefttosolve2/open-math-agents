import OMAStatements.S_mo_253095

-- The rows are those of left multiplication in the complex numbers,
-- quaternions and octonions, recorded as indices and signs.
private def index2 : Fin 2 → Fin 2 → Fin 2 :=
  ![![0, 1],
    ![1, 0]]

private def sign2 : Fin 2 → Fin 2 → ℤ :=
  ![![1, -1],
    ![1, 1]]

private def index4 : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
    ![1, 0, 3, 2],
    ![2, 3, 0, 1],
    ![3, 2, 1, 0]]

private def sign4 : Fin 4 → Fin 4 → ℤ :=
  ![![1, -1, -1, -1],
    ![1, 1, -1, 1],
    ![1, 1, 1, -1],
    ![1, -1, 1, 1]]

private def index8 : Fin 8 → Fin 8 → Fin 8 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7],
    ![1, 0, 3, 2, 5, 4, 7, 6],
    ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 2, 1, 0, 7, 6, 5, 4],
    ![4, 5, 6, 7, 0, 1, 2, 3],
    ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    ![7, 6, 5, 4, 3, 2, 1, 0]]

private def sign8 : Fin 8 → Fin 8 → ℤ :=
  ![![1, -1, -1, -1, -1, -1, -1, -1],
    ![1, 1, -1, 1, -1, 1, 1, -1],
    ![1, 1, 1, -1, -1, -1, 1, 1],
    ![1, -1, 1, 1, -1, 1, -1, 1],
    ![1, 1, 1, 1, 1, -1, -1, -1],
    ![1, -1, 1, -1, 1, 1, 1, -1],
    ![1, -1, -1, 1, 1, -1, 1, 1],
    ![1, 1, -1, -1, 1, 1, -1, 1]]

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_253095.main := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · refine ⟨index2, sign2, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [sign2]
    · intro x i k
      fin_cases i <;> fin_cases k <;>
        simp [index2, sign2] <;> ring
  · refine ⟨index4, sign4, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [sign4]
    · intro x i k
      fin_cases i <;> fin_cases k <;>
        simp [index4, sign4, Fin.sum_univ_ofNat, Matrix.cons_val] <;> ring
  · refine ⟨index8, sign8, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [sign8]
    · intro x i k
      fin_cases i <;> fin_cases k <;>
        simp [index8, sign8, Fin.sum_univ_ofNat, Matrix.cons_val] <;> ring
