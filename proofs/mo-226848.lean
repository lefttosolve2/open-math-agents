import OMAStatements.S_mo_226848

theorem OMA.solution : type_of% @OMA.S_mo_226848.main := by
  intro y z _ _
  have hd (x : ℤ) :
      ((x + y + z) ∣ (1 - x * y * z)) ↔ ((x + y + z) ∣ (1 + y * z * (y + z))) := by
    have he : 1 + y * z * (y + z) =
        1 - x * y * z + (x + y + z) * (y * z) := by ring
    rw [he, add_comm (1 - x * y * z), dvd_add_right (dvd_mul_right _ _)]
  constructor
  · ext x
    constructor
    · rintro ⟨hn, hx⟩
      exact ⟨x + y + z, ⟨(hd x).mp hx, by omega⟩, by dsimp; omega⟩
    · rintro ⟨d, ⟨hh, hn⟩, rfl⟩
      change d - y - z ≠ 0 ∧ (d - y - z + y + z) ∣ (1 - (d - y - z) * y * z)
      refine ⟨by omega, (hd _).mpr ?_⟩
      rwa [show d - y - z + y + z = d by omega]
  · rintro x ⟨k, hk⟩
    refine ⟨k, k + x * y, ?_⟩
    linear_combination -hk
