import OMAStatements.S_mo_403044

namespace OMA.P_mo_403044

open OMA.S_mo_403044

theorem solution :
    let V : Set (ℝ × ℝ × ℝ) := {v | v.1 + v.2.1 + v.2.2 = 0}
    (∀ v ∈ V, ∃! ab : ℝ × ℝ, v = (ab.1, ab.2, -ab.1 - ab.2)) ∧
    (∀ v ∈ V, v ≠ 0 → ∀ l : ℝ, (v.2.2, v.1, v.2.1) ≠ l • v) := by
  dsimp only
  constructor
  · rintro ⟨x, y, z⟩ hv
    simp only [Set.mem_setOf_eq] at hv
    refine ⟨(x, y), ?_, ?_⟩
    · ext <;> dsimp <;> linarith
    · rintro ⟨a, b⟩ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.1.symm hab.2.1.symm
  · rintro ⟨x, y, z⟩ hv hne l heq
    simp only [Set.mem_setOf_eq] at hv
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at heq
    rcases heq with ⟨h1, h2, h3⟩
    have hcube : (l ^ 3 - 1) * x = 0 ∧ (l ^ 3 - 1) * y = 0 ∧ (l ^ 3 - 1) * z = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · linear_combination -h2 - l * h3 - l ^ 2 * h1
      · linear_combination -h3 - l * h1 - l ^ 2 * h2
      · linear_combination -h1 - l * h2 - l ^ 2 * h3
    have hl1 : l = 1 := by
      by_contra hne1
      have hfac : l ^ 3 - 1 = (l - 1) * (l ^ 2 + l + 1) := by ring
      have hquad : 0 < l ^ 2 + l + 1 := by nlinarith [sq_nonneg (l + 1 / 2)]
      have hl3 : l ^ 3 - 1 ≠ 0 := by
        rw [hfac]
        exact mul_ne_zero (sub_ne_zero.mpr hne1) hquad.ne'
      have hx0 : x = 0 := (mul_eq_zero.mp hcube.1).resolve_left hl3
      have hy0 : y = 0 := (mul_eq_zero.mp hcube.2.1).resolve_left hl3
      have hz0 : z = 0 := (mul_eq_zero.mp hcube.2.2).resolve_left hl3
      exact hne (by subst hx0 hy0 hz0; rfl)
    subst hl1
    have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    exact hne (by subst hx0 hy0 hz0; rfl)

end OMA.P_mo_403044

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := OMA.P_mo_403044.solution
