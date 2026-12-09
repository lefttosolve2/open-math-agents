import OMAReductions.R_oeis_a061358_R1_H2_R1

-- Step oeis-a061358.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a061358.R1.H2.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 → 0 < OMA.S_oeis_a061358.a (2 * n)
-- The merged reduction module proves the hypothesis itself (theorem H1_holds), so this file only
-- records that theorem as the solution.

theorem OMA.solution : OMA.R_oeis_a061358_R1_H2_R1.H1 := OMA.R_oeis_a061358_R1_H2_R1.H1_holds
