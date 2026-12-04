import OMAStatements.S_mo_410392
import Mathlib.Analysis.Real.Pi.Bounds

-- Problem: Inserting points into a polygon
-- Upstream: formal-conjectures statements/mo-410392.lean:0 (declaration OMA.S_mo_410392.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨![(0, 0), (1, 0), (0, 1), (1, 1)], ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp
  · intro k l hkl
    rw [Real.one_le_sqrt]
    fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;> norm_num
  · have hp : (5 : ℝ) / Real.pi < 2 := by
      rw [div_lt_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]
    have h1 : Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) ≤ 1 := by
      rw [Int.floor_le_iff]
      norm_num
      linarith
    omega
