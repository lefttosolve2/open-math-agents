import OMAStatements.S_mo_456216

open OMA.S_mo_456216 in
theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [iterateDist]
  · unfold iterateDist
    simp_rw [edist_comm]
  · unfold iterateDist
    refine iSup₂_le fun x n => ?_
    calc edist (f^[n] x) (h^[n] x) ≤ edist (f^[n] x) (g^[n] x) + edist (g^[n] x) (h^[n] x) :=
          edist_triangle _ _ _
      _ ≤ (⨆ x, ⨆ n : ℕ, edist (f^[n] x) (g^[n] x)) + ⨆ x, ⨆ n : ℕ, edist (g^[n] x) (h^[n] x) :=
          add_le_add (le_iSup₂ (f := fun x n => edist (f^[n] x) (g^[n] x)) x n)
            (le_iSup₂ (f := fun x n => edist (g^[n] x) (h^[n] x)) x n)
  · constructor
    · intro h0
      funext x
      have : edist (f^[1] x) (g^[1] x) ≤ iterateDist f g :=
        le_iSup₂ (f := fun x n => edist (f^[n] x) (g^[n] x)) x 1
      rw [h0, nonpos_iff_eq_zero, edist_eq_zero] at this
      simpa using this
    · rintro rfl
      simp [iterateDist]
