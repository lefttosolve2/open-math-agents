import OMAStatements.S_mo_201827

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' : |x| ≤ 1 - s := by linarith
    have h₂' : |x - t| ≤ 1 - s := by linarith
    rw [abs_le] at h₁' h₂'
    have h : |x - t / 2| ≤ 1 - t / 2 - s := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  · intro h
    have h' : |x - t / 2| ≤ 1 - t / 2 - s := by linarith
    rw [abs_le] at h'
    constructor
    · have : |x| ≤ 1 - s := by rw [abs_le]; constructor <;> linarith
      linarith
    · have : |x - t| ≤ 1 - s := by rw [abs_le]; constructor <;> linarith
      linarith