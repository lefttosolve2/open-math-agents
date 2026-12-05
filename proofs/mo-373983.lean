import OMAStatements.S_mo_373983

open OMA.S_mo_373983

private abbrev M := Matrix (Fin 2) (Fin 2) ℚ

local instance : LieRing M := LieRing.ofAssociativeRing

private def upper : M := !![0, 1; 0, 0]

private def lower : M := !![0, 0; 1, 0]

private noncomputable def testMap (g : ℕ) : SurfaceLie g →ₗ⁅ℚ⁆ M :=
  FreeLieAlgebra.lift ℚ (Sum.elim (fun i => if i = 0 then upper else 0)
    (fun i => if i = 0 then lower else 0))

private theorem testA (g : ℕ) (i : Fin (g + 1)) :
    testMap g (a g i) = if i = 0 then upper else 0 := by
  simp [testMap, a]

private theorem testB (g : ℕ) (i : Fin (g + 1)) :
    testMap g (b g i) = if i = 0 then lower else 0 := by
  simp [testMap, b]

private theorem testOmega (g : ℕ) : testMap g (omega g) = ⁅upper, lower⁆ := by
  rw [OMA.S_mo_373983.omega, map_sum, Fin.sum_univ_succ]
  simp [LieHom.map_lie, testA, testB]

theorem OMA.solution : type_of% @OMA.S_mo_373983.main := by
  intro g
  refine ⟨LieDerivation.ad ℚ (SurfaceLie g) (omega g), ?_, by simp, ?_⟩
  · intro h
    have hZero : ⁅omega g, a g 0⁆ = 0 := by
      simpa using congrArg (fun D : LieDerivation ℚ (SurfaceLie g) (SurfaceLie g) =>
        D (a g 0)) h
    have hMatrix : ⁅⁅upper, lower⁆, upper⁆ = 0 := by
      simpa [LieHom.map_lie, testOmega, testA] using congrArg (testMap g) hZero
    have hEntry := congrArg (fun A : M => A 0 1) hMatrix
    norm_num [LieRing.of_associative_ring_bracket, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      upper, lower] at hEntry
  · intro E hE
    rw [LieDerivation.lie_der_ad_eq_ad_der, hE, map_zero]
