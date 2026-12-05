import OMAStatements.S_mo_264074
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264074.main) := by
  intro h
  obtain ⟨c, hc, h⟩ := h 3 3 2 (by norm_num) (by norm_num) (by norm_num)
  have hd : (2 + c ^ 2 : ℝ) ≠ 0 := by positivity
  have hc0 : c ≠ 0 := hc.ne'
  obtain ⟨i, hi⟩ := h
    !![c ^ 2, -2 * c, 2; -2 * c, 2 - c ^ 2, 2 * c; 0, 0, 0]
    1
    !![c ^ 2 / (2 + c ^ 2), -2 * c / (2 + c ^ 2), 2 / (2 + c ^ 2);
       -2 * c / (2 + c ^ 2), (2 - c ^ 2) / (2 + c ^ 2), 2 * c / (2 + c ^ 2);
       2 / (2 + c ^ 2), 2 * c / (2 + c ^ 2), c ^ 2 / (2 + c ^ 2)]
    ![2 + c ^ 2, 2 + c ^ 2, 0]
    (by simp)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring)
    (by
      rw [Fin.antitone_iff_succ_le]
      intro i
      fin_cases i <;> simp <;> positivity)
    (by
      intro j
      fin_cases j <;> simp <;> positivity)
    (by
      intro j
      fin_cases j <;> simp <;> positivity)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_two] at hg
      have h0 := congrFun hg 0
      have h1 := congrFun hg 1
      simp [Matrix.col] at h0 h1
      have e1 : g 1 * (c * (2 + c ^ 2)) = 0 := by linear_combination (-2) * h0 - c * h1
      have g1 : g 1 = 0 := by
        rcases mul_eq_zero.mp e1 with h | h
        · exact h
        · exact absurd h (mul_ne_zero hc0 hd)
      have e0 : g 0 * c ^ 2 = 0 := by rw [g1] at h0; linear_combination h0
      have g0 : g 0 = 0 := by
        rcases mul_eq_zero.mp e0 with h | h
        · exact h
        · exact absurd h (pow_ne_zero 2 hc0)
      intro i
      fin_cases i
      · exact g0
      · exact g1)
    (by
      intro j
      rw [Submodule.mem_span_range_iff_exists_fun]
      fin_cases j
      · refine ⟨![1, 0], ?_⟩
        rw [Fin.sum_univ_two]
        ext r
        fin_cases r <;> simp [Matrix.col]
      · refine ⟨![0, 1], ?_⟩
        rw [Fin.sum_univ_two]
        ext r
        fin_cases r <;> simp [Matrix.col]
      · refine ⟨![-2 / c ^ 2, -2 / c], ?_⟩
        rw [Fin.sum_univ_two]
        ext r
        fin_cases r <;> simp [Matrix.col] <;> field_simp <;> ring)
  fin_cases i
  · have := hi ![0, 2 - c ^ 2, 2 * c] (by
      intro j hj
      fin_cases j <;> simp at hj ⊢)
    simp [Finset.sum_filter, Fin.sum_univ_three, Equiv.swap_apply_def] at this
    have key : (-(2 * c) / (2 + c ^ 2) * (2 - c ^ 2) + 2 / (2 + c ^ 2) * (2 * c)) ^ 2 +
        (2 * c / (2 + c ^ 2) * (2 - c ^ 2) + c ^ 2 / (2 + c ^ 2) * (2 * c)) ^ 2 =
        4 * c ^ 2 * (c ^ 4 + 4) / (2 + c ^ 2) ^ 2 := by
      field_simp
      ring
    rw [key, le_div_iff₀ (by positivity)] at this
    have hpos : 0 < c ^ 2 * (4 + c ^ 4) * (4 * c ^ 2 + c ^ 4) := by positivity
    nlinarith [this, hpos]
  · have := hi ![0, -c, 1] (by
      intro j hj
      fin_cases j <;> simp at hj ⊢)
    simp [Finset.sum_filter, Fin.sum_univ_three] at this
    have key : (-((2 - c ^ 2) / (2 + c ^ 2) * c) + 2 * c / (2 + c ^ 2)) ^ 2 +
        (-(2 * c / (2 + c ^ 2) * c) + c ^ 2 / (2 + c ^ 2)) ^ 2 =
        c ^ 4 * (c ^ 2 + 1) / (2 + c ^ 2) ^ 2 := by
      field_simp
      ring
    rw [key, le_div_iff₀ (by positivity)] at this
    have hpos : 0 < c ^ 2 * (c ^ 2 + 1) * (4 + 3 * c ^ 2 + c ^ 4) := by positivity
    nlinarith [this, hpos]
