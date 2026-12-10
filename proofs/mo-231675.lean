import OMAStatements.S_mo_231675

private lemma real_div_le_iff (d t x : ℕ) (hd : 0 < d) :
    ((x : ℝ) / d ≤ t ↔ x ≤ d * t) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  constructor
  · intro h
    have h2 : (x : ℝ) ≤ ((d * t : ℕ) : ℝ) := by
      push_cast
      linarith [h]
    exact_mod_cast h2
  · intro h
    have h2 : (x : ℝ) ≤ ((d * t : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h2
    linarith [h2]

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  refine ⟨fun x => real_div_le_iff d t x hd, ?_⟩
  simp
