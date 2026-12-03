import OMAStatements.S_mo_155506
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155506.main) := by

  intro h
  have hc : OMA.S_mo_155506.y₁ * OMA.S_mo_155506.y₂ =
      OMA.S_mo_155506.y₂ * OMA.S_mo_155506.y₁ := by
    ext m
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, OMA.S_mo_155506.y₁,
      OMA.S_mo_155506.y₂, Equiv.coe_fn_mk]
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · have h1 : (m + 2) % 2 = 0 := by omega
      simp [hm, h1]
    · have h1 : (m + 2) % 2 = 1 := by omega
      simp [hm, h1]
  unfold OMA.S_mo_155506.x₁ OMA.S_mo_155506.x₂ at h
  rw [mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hc] at h
  have h2 := MonoidAlgebra.of_injective (add_left_cancel h)
  have h3 := congrArg (fun e : Equiv.Perm ℤ => e 0) h2
  simp [OMA.S_mo_155506.y₁, OMA.S_mo_155506.s₁] at h3
