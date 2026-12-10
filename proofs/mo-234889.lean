import OMAStatements.S_mo_234889
import Mathlib
open OMA.S_mo_234889 in
theorem OMA.solution : type_of% @OMA.S_mo_234889.main := by
  intro P _
  have h1 : delta P = colSum P 0 - rowSum P 0 := by simp only [delta, colSum, rowSum]; ring
  have h2 : delta P = rowSum P 1 - colSum P 1 := by simp only [delta, colSum, rowSum]; ring
  refine ⟨h1, h2, ?_⟩
  rw [← h1, ← h2, min_self]
