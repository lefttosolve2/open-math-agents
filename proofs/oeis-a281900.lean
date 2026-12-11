import OMAStatements.S_oeis_a281900

open OMA.S_oeis_a281900

private def ones : ℕ → ℕ := fun _ => 1

private lemma ones_runStart (n : ℕ) : runStart ones n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [runStart, ih, ones]

private lemma ones_hasRunProperty : HasRunProperty ones := by
  constructor
  · intro n
    simp [ones]
  · intro n
    have hstart : runStart ones n = 0 := ones_runStart n
    refine ⟨?_, ?_⟩
    · simp [ones]
    · refine ⟨1, ?_⟩
      constructor
      · intro i hi
        have hi1 : i < 1 := by
          simpa [ones] using hi
        have hi0 : i = 0 := by
          omega
        subst i
        simp [ones]
      · rw [hstart]
        simp only [ones]
        norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281900.main) := by
  rintro ⟨a, hA, hcover⟩
  have hmin := hA.2 ones ones_hasRunProperty
  have ha_eq : a = ones := by
    rcases hmin with h_eq | ⟨k, hklt, _⟩
    · exact h_eq.symm
    · exfalso
      have hklt1 : a k < 1 := by
        simpa [ones] using hklt
      have hpos : 0 < a k := hA.1.1 k
      omega
  have h2 := hcover 2 (by norm_num)
  rcases h2 with ⟨i, hi⟩
  have hi1 : a i = 1 := by
    rw [ha_eq]
    simp [ones]
  omega
