import OMAStatements.S_mo_295052

theorem OMA.solution : type_of% @OMA.S_mo_295052.main := by
  intro R _ I _ hfg Q hQ
  have hQp : Q.IsPrime := hQ.1.1
  have hle : I.map (Polynomial.C : R →+* Polynomial R) ≤ Q := hQ.1.2
  obtain ⟨P, hP, hPle⟩ := Ideal.exists_minimalPrimes_le (Ideal.map_le_iff_le_comap.mp hle)
  have hPp : P.IsPrime := hP.1.1
  have h1 : P.map (Polynomial.C : R →+* Polynomial R) ≤ Q :=
    le_trans (Ideal.map_mono hPle) Ideal.map_comap_le
  have h2 : Q ≤ P.map (Polynomial.C : R →+* Polynomial R) :=
    hQ.2 ⟨inferInstance, Ideal.map_mono hP.1.2⟩ h1
  rw [le_antisymm h2 h1]
  exact (hfg P hP).map _
