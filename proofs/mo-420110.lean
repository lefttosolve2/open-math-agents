import OMAStatements.S_mo_420110

/-!
# Proof for mo-420110: Finite matrix-valued measurable functions

We prove `OMA.S_mo_420110.main` by taking `c i j x := F x i j` and expanding
`F x` in the standard matrix-unit basis `Matrix.single i j (1 : ℂ)`.
-/

open OMA.S_mo_420110

/-- Full proof of `OMA.S_mo_420110.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F hF
  refine ⟨fun i j x => F x i j, hF, fun x => ?_⟩
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb
      simp [hjb]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hia]
  · intro ha
    exact absurd (Finset.mem_univ a) ha
