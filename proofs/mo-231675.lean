import OMAStatements.S_mo_231675

open OMA.S_mo_231675

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  have hdℝ : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast hd
  constructor
  · intro x
    rw [div_le_iff₀ hdℝ]
    constructor
    · intro h
      have h' : (x : ℝ) ≤ ((d * t : ℕ) : ℝ) := by
        calc
          (x : ℝ) ≤ (t : ℝ) * (d : ℝ) := h
          _ = ((d * t : ℕ) : ℝ) := by
            push_cast
            ring
      exact_mod_cast h'
    · intro h
      have h' : (x : ℝ) ≤ ((d * t : ℕ) : ℝ) := by
        exact_mod_cast h
      calc
        (x : ℝ) ≤ ((d * t : ℕ) : ℝ) := h'
        _ = (t : ℝ) * (d : ℝ) := by
          push_cast
          ring
  · simp
