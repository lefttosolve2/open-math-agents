import OMAStatements.S_mo_352099

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n r C
  refine ⟨fun i => by simp only [r]; positivity, fun i j hij => ?_, fun i j => by simp⟩
  have hp : ((r i, 0) : ℝ × ℝ) ∈ C j := by
    rw [← hij]
    simp [C]
  simp only [C, Set.mem_setOf_eq] at hp
  have hri : 0 < r i := by simp only [r]; positivity
  have hrj : 0 < r j := by simp only [r]; positivity
  have hrr : r i = r j := (pow_left_inj₀ hri.le hrj.le two_ne_zero).mp (by simpa using hp)
  simp only [r] at hrr
  exact Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ)))
