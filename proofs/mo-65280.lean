import OMAStatements.S_mo_65280
import Mathlib

/-- The infinite dihedral group has no element of order three. -/
lemma OMA.dih0_pow_three (x : DihedralGroup 0) (h : x ^ 3 = 1) : x = 1 := by
  cases x with
  | r i =>
    rw [pow_succ, pow_succ, pow_one, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r,
      DihedralGroup.one_def, DihedralGroup.r.injEq] at h
    rw [DihedralGroup.one_def, DihedralGroup.r.injEq]
    have key : ∀ j : ℤ, j + j + j = 0 → j = 0 := by
      intro j hj
      omega
    exact key i h
  | sr i =>
    rw [pow_succ, pow_succ, pow_one, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr,
      DihedralGroup.one_def] at h
    cases h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65280.main) := by
  rintro ⟨π, -, -, s, hs⟩
  have hc3 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ 3 = 1 := by decide
  have hc1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ≠ 1 := by decide
  apply hc1
  have h1 : s (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by
    apply OMA.dih0_pow_three
    rw [← map_pow, hc3, map_one]
  have h2 := DFunLike.congr_fun hs (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h2
  exact h2.symm.trans (by rw [h1, map_one])
