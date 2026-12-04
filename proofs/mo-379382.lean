import OMAStatements.S_mo_379382
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := by
  intro a b c ha
  constructor
  · rintro ⟨r, h1, h2⟩
    have hb : b = -(2 * a * r) := by linear_combination h2
    have hc : c = a * r ^ 2 := by
      have : a * (c - a * r ^ 2) = 0 := by rw [hb] at h1; linear_combination a * h1
      have := (mul_eq_zero.1 this).resolve_left ha
      linear_combination this
    rw [hb, hc]; ring
  · intro h
    refine ⟨-b / (2 * a), ?_, ?_⟩
    · have e : a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c =
          -(b ^ 2 - 4 * a * c) / (4 * a) := by
        field_simp
        ring
      rw [e, h]
      simp
    · field_simp
      ring
