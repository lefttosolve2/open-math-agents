import OMAStatements.S_mo_265687
open OMA.S_mo_265687
theorem OMA.solution : type_of% @OMA.S_mo_265687.main := by
  constructor
  · intro ζ v hζ hv
    have hv' : (ζ - 1) ^ 5 = -5 * v ^ 5 := by linear_combination 5 * hv
    have h5 : (ζ - 1) ^ 5 + 5 * ((ζ - 1) + 2 * (ζ - 1) ^ 2 + 2 * (ζ - 1) ^ 3 + (ζ - 1) ^ 4) = 0 := by
      linear_combination hζ
    linear_combination (1 / 5 : ℂ) * hv' - (1 / 5 : ℂ) * h5
  · intro R _ u v hu hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨-(u ^ 3 + 2 * u ^ 2 + 2 * u + 1), by linear_combination hv + hu⟩
    · exact ⟨-(u ^ 3 + 2 * u ^ 2 + 2 * u + 1) * (8 + 10 * u + 8 * u ^ 2 + 4 * u ^ 3 + u ^ 4),
        by linear_combination (v ^ 5 + (u + 2 * u ^ 2 + 2 * u ^ 3 + u ^ 4)) * hv +
          (8 + 10 * u + 8 * u ^ 2 + 4 * u ^ 3 + u ^ 4) * hu⟩
    · exact ⟨-(u ^ 3 + 2 * u ^ 2 + 2 * u + 1) *
          (6 + 18 * u + 35 * u ^ 2 + 48 * u ^ 3 + 48 * u ^ 4 + 35 * u ^ 5 + 18 * u ^ 6 + 6 * u ^ 7 + u ^ 8),
        by linear_combination ((v ^ 5) ^ 2 + v ^ 5 * (u + 2 * u ^ 2 + 2 * u ^ 3 + u ^ 4) +
          (u + 2 * u ^ 2 + 2 * u ^ 3 + u ^ 4) ^ 2) * hv +
          (6 + 18 * u + 35 * u ^ 2 + 48 * u ^ 3 + 48 * u ^ 4 + 35 * u ^ 5 + 18 * u ^ 6 + 6 * u ^ 7 + u ^ 8) * hu⟩
    · exact ⟨(-2 * v ^ 6 + 14 * v ^ 7 - 64 * v ^ 8 + 232 * v ^ 9 - 624 * v ^ 10 + 1392 * v ^ 11 -
          2304 * v ^ 12 + 3024 * v ^ 13 - 2592 * v ^ 14) +
          (225759 + 389150 * u + 326872 * u ^ 2 + 118265 * u ^ 3),
        by linear_combination (1 - 32 * (v ^ 5 + (u + 2 * u ^ 2 + 2 * u ^ 3 + u ^ 4)) +
          7776 * ((v ^ 5) ^ 2 + v ^ 5 * (u + 2 * u ^ 2 + 2 * u ^ 3 + u ^ 4) +
            (u + 2 * u ^ 2 + 2 * u ^ 3 + u ^ 4) ^ 2)) * hv +
          (-225759 + 62368 * u - 96 * u ^ 2 - 15520 * u ^ 3 + 23296 * u ^ 4 + 23328 * u ^ 6 +
            7776 * u ^ 7 + 7776 * u ^ 8) * hu⟩
