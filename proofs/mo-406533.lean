import OMAStatements.S_mo_406533

-- Problem: mo-406533
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_406533.main := by
  intro N _ hN a s z
  show z ∈ spectrum ℝ (OMA.S_mo_406533.lattice N + Matrix.single a a s) ↔ (z • (1 : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) - OMA.S_mo_406533.lattice N).det - s * (z • (1 : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) - OMA.S_mo_406533.lattice N).adjugate a a = 0
  have key : ∀ P : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ, (P - Matrix.single a a s).det = P.det - s * P.adjugate a a := by
    intro P
    have h1 : P - Matrix.single a a s = P.updateRow a (P a + (-s) • Pi.single a 1) := by
      ext i j
      rw [Matrix.sub_apply, Matrix.updateRow_apply, Matrix.single_apply]
      by_cases hi : i = a
      · subst hi
        by_cases hj : j = i
        · subst hj
          rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
          ring
        · rw [if_neg (fun h => hj h.2.symm), if_pos rfl, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul]
          ring
      · rw [if_neg (fun h => hi h.1.symm), if_neg hi, sub_zero]
    rw [h1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, Matrix.adjugate_apply]
    ring
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Algebra.algebraMap_eq_smul_one, ← sub_sub, key]
