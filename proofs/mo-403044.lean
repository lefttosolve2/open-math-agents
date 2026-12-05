import OMAStatements.S_mo_403044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := by

  intro V
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, z⟩ hv
    have hv' : x + y + z = 0 := hv
    refine ⟨(x, y), ?_, ?_⟩
    · show (x, y, z) = (x, y, -x - y)
      rw [show z = -x - y by linarith]
    · rintro ⟨a, b⟩ hab
      simp only [Prod.mk.injEq] at hab
      rw [hab.1, hab.2.1]
  · rintro ⟨x, y, z⟩ hv hne l h
    have hv' : x + y + z = 0 := hv
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have e : x = l * (l * (l * x)) := by rw [← h1, ← h3, ← h2]
    have hx : (l ^ 3 - 1) * x = 0 := by linear_combination (-1 : ℝ) * e
    have hl : l ^ 3 - 1 = (l - 1) * (l ^ 2 + l + 1) := by ring
    have hpos : 0 < l ^ 2 + l + 1 := by nlinarith [sq_nonneg (l + 1 / 2)]
    rcases mul_eq_zero.mp hx with h0 | h0
    · have hl1 : l = 1 := by
        rw [hl] at h0
        rcases mul_eq_zero.mp h0 with h4 | h4
        · linarith
        · linarith
      subst hl1
      simp only [one_mul] at h1 h2 h3
      have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      have hz0 : z = 0 := by linarith
      exact hne (by rw [hx0, hy0, hz0]; rfl)
    · have hz0 : z = 0 := by rw [h1, h0, mul_zero]
      have hy0 : y = 0 := by rw [h3, hz0, mul_zero]
      exact hne (by rw [h0, hy0, hz0]; rfl)
