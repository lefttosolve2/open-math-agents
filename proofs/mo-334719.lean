import OMAStatements.S_mo_334719

open OMA.S_mo_334719

private def castMat {n : ℕ} (M : Mat n ℤ) : Mat n ℝ :=
  (Int.castRingHom ℝ).mapMatrix M

private lemma castMat_mul {n : ℕ} (M N : Mat n ℤ) :
    castMat (M * N) = castMat M * castMat N := by
  classical
  ext i j
  simp [castMat, Matrix.mul_apply]

private lemma castMat_one {n : ℕ} :
    castMat (1 : Mat n ℤ) = (1 : Mat n ℝ) := by
  classical
  ext i j
  by_cases h : i = j <;> simp [castMat, Matrix.one_apply, h]

private lemma castMat_injective {n : ℕ} : Function.Injective (@castMat n) := by
  intro M N h
  ext i j
  have hij := congrFun (congrFun h i) j
  have hij' : (M i j : ℝ) = (N i j : ℝ) := by
    simpa [castMat] using hij
  exact_mod_cast hij'

private lemma cancel_left_unit {n : ℕ} (A : (Mat n ℝ)ˣ) {M N : Mat n ℝ}
    (h : A.val * M = A.val * N) : M = N := by
  have h' := congrArg (fun X : Mat n ℝ => A.inv * X) h
  simpa only [← Matrix.mul_assoc, A.inv_val, Matrix.one_mul] using h'

private lemma relation_of_subset {n : ℕ} (A B : Mat n ℝ)
    (h : lattice B ⊆ lattice A) :
    ∃ C : Mat n ℤ, B = A * castMat C := by
  classical
  have hcol : ∀ j : Fin n, ∃ z : Fin n → ℤ,
      A.mulVec (fun i => (z i : ℝ)) = (fun i => B i j) := by
    intro j
    have hj : (fun i => B i j) ∈ lattice B := by
      refine ⟨Pi.single j (1 : ℤ), ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    obtain ⟨z, hz⟩ := h hj
    exact ⟨z, hz⟩
  choose z hz using hcol
  refine ⟨fun i j => z j i, ?_⟩
  ext i j
  have hij := congrFun (hz j) i
  change B i j = ∑ k, A i k * (z j k : ℝ)
  simpa [Matrix.mulVec, dotProduct] using hij.symm

private lemma lattice_subset_castMat_mul {n : ℕ} (A : Mat n ℝ) (C : Mat n ℤ) :
    lattice (A * castMat C) ⊆ lattice A := by
  classical
  rintro x ⟨z, rfl⟩
  refine ⟨C.mulVec z, ?_⟩
  have hz : (castMat C).mulVec (fun i => (z i : ℝ)) =
      (fun i => (C.mulVec z i : ℝ)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, castMat]
  dsimp only
  rw [← hz]
  simpa only [Matrix.mulVec_mulVec]

theorem OMA.solution : type_of% @OMA.S_mo_334719.main := by
  intro n A B
  constructor
  · intro h
    obtain ⟨C, hC⟩ := relation_of_subset A.val B.val h.ge
    obtain ⟨D, hD⟩ := relation_of_subset B.val A.val h.le
    have hCD : A.val * castMat (C * D) = A.val * 1 := by
      calc
        A.val * castMat (C * D) = A.val * (castMat C * castMat D) := by
          rw [castMat_mul]
        _ = (A.val * castMat C) * castMat D := (Matrix.mul_assoc _ _ _).symm
        _ = B.val * castMat D := by rw [← hC]
        _ = A.val := hD.symm
        _ = A.val * 1 := (Matrix.mul_one _).symm
    have hDC : B.val * castMat (D * C) = B.val * 1 := by
      calc
        B.val * castMat (D * C) = B.val * (castMat D * castMat C) := by
          rw [castMat_mul]
        _ = (B.val * castMat D) * castMat C := (Matrix.mul_assoc _ _ _).symm
        _ = A.val * castMat C := by rw [← hD]
        _ = B.val := hC.symm
        _ = B.val * 1 := (Matrix.mul_one _).symm
    have hCDi : castMat (C * D) = (1 : Mat n ℝ) := cancel_left_unit A hCD
    have hDCi : castMat (D * C) = (1 : Mat n ℝ) := cancel_left_unit B hDC
    have hCDint : C * D = 1 := by
      apply castMat_injective
      rw [hCDi, castMat_one]
    have hDCint : D * C = 1 := by
      apply castMat_injective
      rw [hDCi, castMat_one]
    let U : (Mat n ℤ)ˣ :=
      { val := C
        inv := D
        val_inv := hCDint
        inv_val := hDCint }
    refine ⟨U, ?_⟩
    simpa [U, castMat] using hC
  · rintro ⟨U, hU⟩
    have hU' : B.val = A.val * castMat U.val := by
      simpa [castMat] using hU
    have hA : A.val = B.val * castMat U.inv := by
      symm
      calc
        B.val * castMat U.inv = (A.val * castMat U.val) * castMat U.inv := by
          rw [← hU']
        _ = A.val * (castMat U.val * castMat U.inv) := Matrix.mul_assoc _ _ _
        _ = A.val * castMat (U.val * U.inv) := by rw [castMat_mul]
        _ = A.val := by rw [U.val_inv, castMat_one, Matrix.mul_one]
    apply Set.Subset.antisymm
    · rw [hA]
      exact lattice_subset_castMat_mul B.val U.inv
    · rw [hU']
      exact lattice_subset_castMat_mul A.val U.val
