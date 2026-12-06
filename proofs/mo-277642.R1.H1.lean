import OMAReductions.R_mo_277642_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

theorem OMA.solution : OMA.R_mo_277642_R1.H1 := by
  intro D _ _ fg
  classical
  let K := Subring.center D
  let ι := Fin (Module.finrank K D)
  let ρ := Algebra.leftMulMatrix (Module.finBasis K D)
  obtain ⟨s, hs⟩ := fg.out
  let entry : ↥s × ι × ι → K := fun t => ρ t.1.val t.2.1 t.2.2
  let B := Algebra.adjoin ℤ (Set.range entry)

  -- Multiplication and addition of the generating matrices preserve entries in B.
  have generated : Algebra.adjoin ℤ (s : Set D) ≤
      (B.matrix (n := ι)).comap (ρ.restrictScalars ℤ) := by
    apply Algebra.adjoin_le
    intro x hx i j
    exact Algebra.subset_adjoin ⟨(⟨x, hx⟩, i, j), rfl⟩
  have entries (x : D) : ∀ i j : ι, ρ x i j ∈ B :=
    generated (show x ∈ Algebra.adjoin ℤ (s : Set D) by rw [hs]; trivial)

  -- Each central element acts as its scalar matrix, so a diagonal entry recovers it.
  let i : ι := ⟨0, Module.finrank_pos⟩
  refine ⟨Subalgebra.fg_def.mpr ⟨Set.range entry, Set.finite_range entry, eq_top_iff.mpr ?_⟩⟩
  intro k _
  have hk := entries (algebraMap K D k) i i
  simpa [Matrix.algebraMap_matrix_apply] using hk
