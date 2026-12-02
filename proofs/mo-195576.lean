import OMAStatements.S_mo_195576
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_195576.main := by
  intro h
  let φ : GL (Fin 2) (ZMod 3) →* (ZMod 3)ˣ := Matrix.GeneralLinearGroup.det
  have hc : Subgroup.center (GL (Fin 2) (ZMod 3)) ≤ φ.ker := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    rintro g ⟨a, rfl⟩
    rw [MonoidHom.mem_ker]
    have h2 : ∀ b : (ZMod 3)ˣ, b = 1 ∨ b = -1 := by decide
    ext
    simp [φ]
    exact h2 a
  let ψ := QuotientGroup.lift (Subgroup.center (GL (Fin 2) (ZMod 3))) φ hc
  have hk : commutator (GL (Fin 2) (ZMod 3) ⧸ Subgroup.center (GL (Fin 2) (ZMod 3))) ≤ ψ.ker :=
    Abelianization.commutator_subset_ker ψ
  let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![2, 0; 0, 1]
  have hM : M * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M] <;> decide
  let g0 : GL (Fin 2) (ZMod 3) := ⟨M, M, hM, hM⟩
  have hmem : (QuotientGroup.mk g0 : GL (Fin 2) (ZMod 3) ⧸ Subgroup.center (GL (Fin 2) (ZMod 3))) ∈ ψ.ker := by
    rw [h] at hk; exact hk trivial
  rw [MonoidHom.mem_ker] at hmem
  have : φ g0 = 1 := hmem
  have := congrArg Units.val this
  simp [φ, g0, M, Matrix.det_fin_two] at this
  revert this; decide
