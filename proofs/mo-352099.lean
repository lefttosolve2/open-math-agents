import OMAStatements.S_mo_352099

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n r C
  have hr (i : Fin n) : 0 < r i := by
    change 0 < (i.val : ℝ) + 1
    positivity
  refine ⟨hr, ?_, ?_⟩
  · intro i j hij
    have hp : (r i, (0 : ℝ)) ∈ C i := by simp [C]
    rw [hij] at hp
    have hs : r i ^ 2 = r j ^ 2 := by simpa [C] using hp
    have he := (sq_eq_sq₀ (hr i).le (hr j).le).mp hs
    change (i.val : ℝ) + 1 = (j.val : ℝ) + 1 at he
    have hval : (i.val : ℝ) = (j.val : ℝ) := add_right_cancel he
    exact Fin.ext (by exact_mod_cast hval)
  · intro i j
    simp
