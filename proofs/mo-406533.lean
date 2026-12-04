import OMAStatements.S_mo_406533

open Matrix OMA.S_mo_406533 in
theorem OMA.solution : type_of% @OMA.S_mo_406533.main := by
  classical
  intro N _ _ a s z
  let P := z • (1 : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ) - lattice N
  have he : P - single a a s = P.updateRow a (P a + (-s) • Pi.single a (1:ℝ)) := by
    ext i j
    by_cases hi : i = a <;> by_cases hj : j = a <;>
      simp [updateRow_apply, single, Pi.single_apply, hi, hj, Ne.symm, sub_eq_add_neg, *]
  change z ∈ spectrum ℝ (lattice N + single a a s) ↔ P.det - s * P.adjugate a a = 0
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← sub_sub, isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  change (P - single a a s).det = 0 ↔ P.det - s * P.adjugate a a = 0
  rw [he, det_updateRow_add, det_updateRow_smul, updateRow_eq_self, ← adjugate_apply]
  simp [sub_eq_add_neg]
