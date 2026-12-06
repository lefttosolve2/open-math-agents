import OMAStatements.S_mse_298217

open OMA.S_mse_298217

private lemma run_add (k n : ℕ) : run (n + k) = step^[k] (run n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, run, ih, Function.iterate_succ_apply']

theorem OMA.solution : type_of% @OMA.S_mse_298217.main := by
  have h25 : run 25 = ⟨(-1, 0), 1, false, [(-2, 0), (-1, 2), (-1, 0), (1, 1), (0, -1)]⟩ := rfl
  have h50 : run 50 =
      ⟨(1, -1), 0, false, [(1, -2), (1, 0), (-1, -1), (-2, 0), (0, 0), (-1, 2), (1, 1)]⟩ := by
    rw [show (50 : ℕ) = 25 + 25 by rfl, run_add, h25]
    rfl
  have h75 : run 75 =
      ⟨(-1, -2), 2, true,
        [(-1, 0), (-1, -2), (0, 1), (0, -1), (1, -2), (-2, 0), (-1, 2), (1, 1)]⟩ := by
    rw [show (75 : ℕ) = 50 + 25 by rfl, run_add, h50]
    rfl
  have h100 : run 100 =
      ⟨(0, 0), 1, true,
        [(1, -1), (-1, -1), (-2, -2), (-1, 0), (0, 1), (1, -2), (-2, 0), (-1, 2), (1, 1)]⟩ := by
    rw [show (100 : ℕ) = 75 + 25 by rfl, run_add, h75]
    rfl
  have h125 : run 125 =
      ⟨(-1, -2), 2, true,
        [(-1, 0), (-2, 1), (1, -1), (-2, -2), (0, 1), (1, -2), (-1, 2), (1, 1)]⟩ := by
    rw [show (125 : ℕ) = 100 + 25 by rfl, run_add, h100]
    rfl
  have h150 : run 150 =
      ⟨(-3, 1), 2, false,
        [(-1, 1), (0, 0), (-2, 0), (-1, -2), (1, -1), (-2, -2), (0, 1), (1, -2), (-1, 2), (1, 1)]⟩ := by
    rw [show (150 : ℕ) = 125 + 25 by rfl, run_add, h125]
    rfl
  have h175 : run 175 =
      ⟨(-1, 2), 0, true,
        [(-2, -1), (-2, 1), (-3, 2), (0, 0), (-1, -2), (1, -1), (-2, -2), (0, 1), (1, -2),
          (-1, 2), (1, 1)]⟩ := by
    rw [show (175 : ℕ) = 150 + 25 by rfl, run_add, h150]
    rfl
  have h200 : run 200 =
      ⟨(-1, 1), 0, false,
        [(-1, 0), (-3, 1), (-1, 1), (0, 2), (-2, -1), (-3, 2), (0, 0), (-1, -2), (1, -1),
          (-2, -2), (0, 1), (1, -2), (1, 1)]⟩ := by
    rw [show (200 : ℕ) = 175 + 25 by rfl, run_add, h175]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [snapshot, h50]
  · simp [snapshot, h100]
  · simp [snapshot, h200]
