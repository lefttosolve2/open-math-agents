import OMAStatements.S_mo_478245

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℤ

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478245.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 2 0
  let rowBound (B : Mat2) (i : Fin 2) : ℕ :=
    Finset.univ.sup (fun j : Fin 2 => (B i j).natAbs)
  let entryBound (B : Mat2) : ℕ := Finset.univ.sup (rowBound B)
  let n : ℕ := C.sup entryBound
  have bound (B : Mat2) (hB : B ∈ C) (i j : Fin 2) : (B i j).natAbs ≤ n := by
    calc
      (B i j).natAbs ≤ rowBound B i := Finset.le_sup (f := fun j => (B i j).natAbs) (Finset.mem_univ j)
      _ ≤ entryBound B := Finset.le_sup (f := rowBound B) (Finset.mem_univ i)
      _ ≤ n := Finset.le_sup (f := entryBound) hB
  let s : ℤ := 2 * ((n : ℤ) + 1)
  have hlarge : n < s.natAbs := by
    have hs : s = ((2 * (n + 1) : ℕ) : ℤ) := by simp [s]
    rw [hs, Int.natAbs_natCast]
    omega
  let D : Mat2 := Matrix.diagonal ![1, 0]
  let A : Mat2 := s • D
  have hsymm : A.IsSymm := by
    change A.transpose = A
    ext i j
    change s * D j i = s * D i j
    by_cases hij : i = j
    · subst j
      rfl
    · simp [D, hij, Ne.symm hij]
  have heven (i : Fin 2) : Even (A i i) := by
    refine ⟨((n : ℤ) + 1) * D i i, ?_⟩
    change s * D i i = _
    dsimp [s]
    ring
  have hdet : A.det = 0 := by
    simp [A, D, Matrix.det_diagonal, Fin.prod_univ_two]
  obtain ⟨B, hB, U, hU⟩ := hC A hsymm heven hdet
  let V : Mat2 := ↑(U⁻¹)
  have hvu : V * (U : Mat2) = 1 := by simp [V]
  have ht : (U : Mat2).transpose * V.transpose = 1 := by
    rw [← Matrix.transpose_mul, hvu, Matrix.transpose_one]
  have hback : B = V * A * V.transpose := by
    rw [hU]
    calc
      B = (V * (U : Mat2)) * B * ((U : Mat2).transpose * V.transpose) := by
        rw [hvu, ht, one_mul, mul_one]
      _ = V * ((U : Mat2) * B * (U : Mat2).transpose) * V.transpose := by
        simp only [mul_assoc]
  have hscale : B = s • (V * D * V.transpose) := by
    rw [hback]
    simp only [A, Matrix.mul_smul, Matrix.smul_mul]
  have hzero : B = 0 := by
    ext i j
    change B i j = 0
    have hentry : B i j = s * (V * D * V.transpose) i j :=
      congrArg (fun M : Mat2 => M i j) hscale
    by_contra hb
    have hw : (V * D * V.transpose) i j ≠ 0 := by
      intro hz
      exact hb (by rw [hentry, hz, mul_zero])
    have hpos : 0 < ((V * D * V.transpose) i j).natAbs :=
      Nat.pos_of_ne_zero (by simpa using hw)
    have hle : s.natAbs ≤ (B i j).natAbs := by
      rw [hentry]
      exact (Nat.le_mul_of_pos_right _ hpos).trans_eq (Int.natAbs_mul s _).symm
    exact (not_le_of_gt hlarge) (hle.trans (bound B hB i j))
  have hA : A = 0 := by rw [hU, hzero, mul_zero, zero_mul]
  have h00 := congrArg (fun M : Mat2 => M 0 0) hA
  change s * D 0 0 = 0 at h00
  have hs0 : s = 0 := by simpa [D] using h00
  simp [hs0] at hlarge
