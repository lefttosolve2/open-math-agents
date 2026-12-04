import OMAStatements.S_oeis_a396593

open OMA.S_oeis_a396593

theorem OMA.solution : type_of% @OMA.S_oeis_a396593.main := by
  intro h
  constructor
  · intro k hk
    have h₀ := h k hk
    have h₁ := h (k + 1) (by omega)
    change (diff k 0 - diff k 1) + (diff k 1 - diff k 0) = 1 at h₁
    omega
  · intro k n h₀ h₁
    rw [diff]
    rcases h₀ with he | he <;> rcases h₁ with hf | hf <;> simp [he, hf]
