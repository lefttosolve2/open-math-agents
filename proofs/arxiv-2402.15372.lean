import OMAStatements.S_arxiv_2402_15372

open OMA.S_arxiv_2402_15372

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d hn u _ hspread
  have hm : (0 : ℤ) < (n : ℤ) + d + 1 := by positivity
  unfold cliqueWeight
  constructor
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨h0, h1⟩ := h i
    exact Int.ediv_eq_zero_of_lt h0 (by linarith)
  · intro hsum
    by_contra hbad
    push Not at hbad
    obtain ⟨i, hi⟩ := hbad
    by_cases hneg : u i < 0
    · have hle : ∀ j, u j / ((n : ℤ) + d + 1) ≤ 0 := by
        intro j
        have : u j < 0 + 1 * ((n : ℤ) + d + 1) := by linarith [hspread j i]
        have := (Int.ediv_lt_iff_lt_mul hm).mpr (show u j < 1 * ((n : ℤ) + d + 1) by linarith)
        omega
      have hlt : u i / ((n : ℤ) + d + 1) < 0 := (Int.ediv_lt_iff_lt_mul hm).mpr (show u i < 0 * ((n : ℤ) + d + 1) by linarith)
      have h2 : ∑ j, (-(u j / ((n : ℤ) + d + 1))) ≥ -(u i / ((n : ℤ) + d + 1)) :=
        Finset.single_le_sum (f := fun j => -(u j / ((n : ℤ) + d + 1)))
          (fun j _ => by linarith [hle j]) (Finset.mem_univ i)
      rw [Finset.sum_neg_distrib, hsum] at h2
      linarith
    · have hbig : (n : ℤ) + d < u i := hi (by linarith)
      have hge : ∀ j, 0 ≤ u j / ((n : ℤ) + d + 1) := by
        intro j
        exact Int.ediv_nonneg (by linarith [hspread i j]) hm.le
      have hpos : 1 ≤ u i / ((n : ℤ) + d + 1) :=
        (Int.le_ediv_iff_mul_le hm).mpr (by linarith)
      have h2 : u i / ((n : ℤ) + d + 1) ≤ ∑ j, u j / ((n : ℤ) + d + 1) :=
        Finset.single_le_sum (f := fun j => u j / ((n : ℤ) + d + 1))
          (fun j _ => hge j) (Finset.mem_univ i)
      rw [hsum] at h2
      linarith
