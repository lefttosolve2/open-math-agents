import OMAStatements.S_mo_14253
import Mathlib

theorem OMA.mo14253_phi : ∃ φ : OMA.S_mo_14253.M →* Matrix (Fin 2) (Fin 2) ℤ,
    φ OMA.S_mo_14253.g1 = !![0, 1; 1, 0] ∧ φ OMA.S_mo_14253.g2 = !![1, 0; 0, 0] := by
  refine ⟨PresentedMonoid.lift
    (fun i : Fin 2 => if i = 0 then !![0, 1; 1, 0] else !![1, 0; 0, 0]) ?_, ?_, ?_⟩
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, map_one, FreeMonoid.lift_eval_of]
      decide
    · simp only [map_mul, FreeMonoid.lift_eval_of]
      decide
  · rfl
  · rfl

theorem OMA.mo14253_ne :
    OMA.S_mo_14253.g2 * OMA.S_mo_14253.g1 ≠ 1 ∧
    OMA.S_mo_14253.g2 * OMA.S_mo_14253.g1 ≠ OMA.S_mo_14253.g1 ∧
    OMA.S_mo_14253.g2 * OMA.S_mo_14253.g1 ≠ OMA.S_mo_14253.g2 ∧
    OMA.S_mo_14253.g1 * OMA.S_mo_14253.g2 ≠ 1 ∧
    OMA.S_mo_14253.g1 * OMA.S_mo_14253.g2 ≠ OMA.S_mo_14253.g1 ∧
    OMA.S_mo_14253.g1 * OMA.S_mo_14253.g2 ≠ OMA.S_mo_14253.g2 ∧
    OMA.S_mo_14253.g1 * OMA.S_mo_14253.g2 ≠ OMA.S_mo_14253.g2 * OMA.S_mo_14253.g1 := by
  obtain ⟨φ, h1, h2⟩ := OMA.mo14253_phi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> replace h := congrArg φ h <;>
    simp only [map_mul, map_one, h1, h2] at h <;> revert h <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  classical
  rintro ⟨g3, hg3⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := OMA.mo14253_ne
  obtain ⟨a, b, c, d, h⟩ := hg3 (MonoidAlgebra.of ℝ OMA.S_mo_14253.M
    (OMA.S_mo_14253.g2 * OMA.S_mo_14253.g1))
  obtain ⟨a', b', c', d', h'⟩ := hg3 (MonoidAlgebra.of ℝ OMA.S_mo_14253.M
    (OMA.S_mo_14253.g1 * OMA.S_mo_14253.g2))
  have e1 := congrArg (fun x => x.coeff (OMA.S_mo_14253.g2 * OMA.S_mo_14253.g1)) h
  have e2 := congrArg (fun x => x.coeff (OMA.S_mo_14253.g2 * OMA.S_mo_14253.g1)) h'
  have e3 := congrArg (fun x => x.coeff (OMA.S_mo_14253.g1 * OMA.S_mo_14253.g2)) h'
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul] at e1 e2 e3
  simp only [n1.symm, n2.symm, n3.symm, n4.symm, n5.symm, n6.symm, n7, if_true, if_false,
    mul_zero, zero_add, add_zero] at e1 e2 e3
  have hd' : d' ≠ 0 := by
    rintro rfl
    simp at e3
  have hz : g3.coeff (OMA.S_mo_14253.g2 * OMA.S_mo_14253.g1) = 0 := by
    rcases mul_eq_zero.mp e2.symm with h0 | h0
    · exact absurd h0 hd'
    · exact h0
  rw [hz] at e1
  simp at e1
