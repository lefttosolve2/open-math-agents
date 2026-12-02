import OMAStatements.S_mse_683067
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_683067.main := by
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hb : b = d := by linarith
    have ha : a = c := by linarith
    rw [ha, hb]
  · rintro ⟨u, v⟩
    refine ⟨((u + 2 * v) / 3, (u - v) / 3), ?_⟩
    refine Prod.ext ?_ ?_ <;> simp <;> ring
