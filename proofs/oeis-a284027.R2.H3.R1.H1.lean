import OMAReductions.R_oeis_a284027_R2_H3_R1

-- Step oeis-a284027.R2.H3.R1.H1: hypothesis H1 of reduction oeis-a284027.R2.H3.R1
-- Credit: @thehalvo
-- H1 := ∀ t : ℕ, 22 ≤ t → t ≤ 28 → t % 4 = 1 →     cell 782 t 4 1 = true ∧ cell 782 t 3 2 = false

open OMA.R_oeis_a284027_R2

/- The only admissible time is 25. Three applications of the local rule
express both cells in terms of the certified grid at time 22. -/
theorem OMA.solution : OMA.R_oeis_a284027_R2_H3_R1.H1 := by
  intro t hlo hhi hphase
  obtain rfl : t = 25 := by omega
  have step25 := cell_succ 24
  have step24 := cell_succ 23
  have step23 := cell_succ 22
  rw [show (24 : ℕ) + 1 = 25 from rfl] at step25
  rw [show (23 : ℕ) + 1 = 24 from rfl] at step24
  rw [show (22 : ℕ) + 1 = 23 from rfl] at step23
  simp only [step25, step24, step23, cell_eq_gridVal 22 le_rfl]
  decide
