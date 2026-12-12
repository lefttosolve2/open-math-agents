import OMAStatements.S_mo_231675
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  refine ⟨fun x => ?_, by simp⟩
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  constructor
  · intro h
    have h2 : ((x:ℕ):ℝ) ≤ ((d * t : ℕ):ℝ) := by push_cast; linarith
    exact_mod_cast h2
  · intro h
    have h2 : ((x:ℕ):ℝ) ≤ ((d * t : ℕ):ℝ) := by exact_mod_cast h
    push_cast at h2; linarith
