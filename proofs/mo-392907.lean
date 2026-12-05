import OMAStatements.S_mo_392907

theorem OMA.solution : type_of% @OMA.S_mo_392907.main := by
  intro f K hf x h hn
  apply (div_le_iff₀ (abs_pos.mpr hn)).mpr
  calc
    |f (x-h) + f (x+h) - 2*f x| = |(f (x-h) - f x) + (f (x+h) - f x)| := by congr 1; ring
    _ ≤ |f (x-h) - f x| + |f (x+h) - f x| := abs_add_le _ _
    _ ≤ 2*K*|h| := by
      have h₁ := hf (x-h) x
      have h₂ := hf (x+h) x
      rw [show x-h-x = -h by ring, abs_neg] at h₁
      rw [show x+h-x = h by ring] at h₂
      linarith
