import OMAStatements.S_mo_261343
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r h₁
  constructor
  · rintro ⟨x, hx, heq⟩
    have hxform : x = -a₀ / a₁ := by
      apply (eq_div_iff h₁).2
      linarith [heq]
    have habs : |x| = |a₀| / |a₁| := by
      rw [hxform, abs_div, abs_neg]
    rw [habs] at hx
    have hpos : 0 < |a₁| := abs_pos.mpr h₁
    field_simp at *
    assumption
  · intro h
    refine ⟨-a₀ / a₁, ?_, ?_⟩
    · rw [abs_div, abs_neg]
      have hpos : 0 < |a₁| := abs_pos.mpr h₁
      field_simp
      linarith
    · field_simp
      ring_nf at *
