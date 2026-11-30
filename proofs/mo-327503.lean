import OMAStatements.S_mo_327503

open Matrix ComplexConjugate OMA.S_mo_327503

private lemma doubled_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    doubled (A * B) = doubled A * doubled B := by
  have h := Matrix.map_mul (L := A) (M := B) (f := starRingEnd ℂ)
  change (A * B).map conj = A.map conj * B.map conj at h
  simp [doubled, fromBlocks_multiply, h]

private lemma extension_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A B : Matrix (Σ i, κ i) (Σ i, κ i) ℂ) : extension (A * B) = extension A * extension B := by
  change reindexRingEquiv ℂ (interleave κ) (doubled (A * B)) =
    reindexRingEquiv ℂ (interleave κ) (doubled A) *
      reindexRingEquiv ℂ (interleave κ) (doubled B)
  rw [doubled_mul, map_mul]

private lemma extension_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    extension (1 : Matrix (Σ i, κ i) (Σ i, κ i) ℂ) = 1 := by
  have h : doubled (1 : Matrix (Σ i, κ i) (Σ i, κ i) ℂ) = 1 := by
    simp [doubled, Matrix.map_one (starRingEnd ℂ), fromBlocks_one]
  change reindexRingEquiv ℂ (interleave κ) (doubled 1) = 1
  rw [h, map_one]

theorem OMA.solution : type_of% @OMA.S_mo_327503.main := by
  intro ι _ _ κ _ _ A J V W hVW hWV hA
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · ext i j
    simp [extension, reindex_apply, submatrix_apply]
  · rw [← extension_mul, hVW, extension_one]
  · rw [← extension_mul, hWV, extension_one]
  · rw [hA, extension_mul, extension_mul]
