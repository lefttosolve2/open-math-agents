import OMAStatements.S_mo_155506
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by
  intro h
  have hne1 : OMA.S_mo_155506.y₁ * OMA.S_mo_155506.y₂ ≠
      OMA.S_mo_155506.y₁ * OMA.S_mo_155506.s₁ := by
    intro e
    have h0 := Equiv.congr_fun e 0
    revert h0
    decide +kernel
  have hne2 : OMA.S_mo_155506.y₂ * OMA.S_mo_155506.y₁ ≠
      OMA.S_mo_155506.y₁ * OMA.S_mo_155506.s₁ := by
    intro e
    have h0 := Equiv.congr_fun e 0
    revert h0
    decide +kernel
  have hne3 : OMA.S_mo_155506.s₁ * OMA.S_mo_155506.y₁ ≠
      OMA.S_mo_155506.y₁ * OMA.S_mo_155506.s₁ := by
    intro e
    have h0 := Equiv.congr_fun e 0
    revert h0
    decide +kernel
  have h1 := congrArg (fun f : MonoidAlgebra ℚ (Equiv.Perm ℤ) =>
    f.coeff (OMA.S_mo_155506.y₁ * OMA.S_mo_155506.s₁)) h
  simp [OMA.S_mo_155506.x₁, OMA.S_mo_155506.x₂, mul_add, add_mul,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
    hne1, hne2, hne3] at h1
