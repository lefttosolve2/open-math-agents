import OMAStatements.S_oeis_a013640

open OMA.S_oeis_a013640

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a013640.main) := by
  rintro ⟨peak, rising, falling⟩
  by_cases h : (12 : Fin 21) ≤ peak
  · have hh := rising 12 13 (by decide)
    by_cases h' : (13 : Fin 21) ≤ peak
    · exact (by decide : ¬ (faceVector[12]! ≤ faceVector[13]!)) (hh h')
    · have he : peak = 12 := by
        apply Fin.ext
        change 12 ≤ peak.val at h
        change ¬ 13 ≤ peak.val at h'
        change peak.val = 12
        omega
      subst peak
      exact (by decide : ¬ (faceVector[14]! ≤ faceVector[13]!))
        (falling 13 14 (by decide) (by decide))
  · have h' : peak ≤ (13 : Fin 21) := by
      change ¬ 12 ≤ peak.val at h
      change peak.val ≤ 13
      omega
    exact (by decide : ¬ (faceVector[14]! ≤ faceVector[13]!))
      (falling 13 14 h' (by decide))
