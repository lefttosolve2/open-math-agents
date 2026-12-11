import OMAStatements.S_arxiv_2402_15372

open OMA.S_arxiv_2402_15372

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d _ u _ hcompact
  let m : ℤ := (n : ℤ) + d + 1
  have hm : 0 < m := by dsimp [m]; positivity
  change (∀ i, 0 ≤ u i ∧ u i ≤ (n : ℤ) + d) ↔ ∑ i, u i / m = 0
  have hmEq : (n : ℤ) + d = m - 1 := by dsimp [m]; omega
  rw [hmEq]
  have hcompact' (i j) : u i - u j ≤ m := hcompact i j
  constructor
  · intro h
    exact Finset.sum_eq_zero fun i _ => Int.ediv_eq_zero_of_lt (h i).1 (by have := (h i).2; omega)
  · intro hsum i
    constructor
    · by_contra! hi
      have hnonpos (j) (_ : j ∈ Finset.univ) : u j / m ≤ 0 := by
        have := hcompact' j i
        apply (Int.ediv_le_iff_le_mul hm).mpr
        simp only [zero_mul, zero_add]
        omega
      have hz := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum i (Finset.mem_univ i)
      exact (Int.ediv_neg_of_neg_of_pos hi hm).ne hz
    · by_contra! hi
      have hnonneg (j) (_ : j ∈ Finset.univ) : 0 ≤ u j / m := by
        have := hcompact' i j
        exact Int.ediv_nonneg (by omega) hm.le
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
      have hlt := ((Int.ediv_eq_iff_of_pos hm).mp hz).2
      simp only [zero_mul, zero_add] at hlt
      omega
