import OMAStatements.S_mo_267607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    have h1 := h 1 1
    simp only [OMA.S_mo_267607.V] at h1
    linarith
  · intro h x y
    simp only [OMA.S_mo_267607.V]
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2),
      mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (sq_nonneg x) (sq_nonneg y))]
  · intro h M
    have hc : 0 < lam - 2 := by linarith
    have hq : 0 ≤ |M| / (lam - 2) := div_nonneg (abs_nonneg M) hc.le
    have ht : 1 ≤ 1 + |M| / (lam - 2) := by linarith
    have hct : (lam - 2) * (1 + |M| / (lam - 2)) = (lam - 2) + |M| := by
      field_simp
    generalize 1 + |M| / (lam - 2) = t at ht hct
    refine ⟨t, t, ?_⟩
    simp only [OMA.S_mo_267607.V]
    have h2 : t ≤ t ^ 2 := by nlinarith
    have h2' : 1 ≤ t ^ 2 := by nlinarith
    have h4 : t ^ 2 ≤ t ^ 4 := by nlinarith
    have h5 : (lam - 2) * t ≤ (lam - 2) * t ^ 4 :=
      mul_le_mul_of_nonneg_left (le_trans h2 h4) hc.le
    have hM : -|M| ≤ M := neg_abs_le M
    have e : t ^ 4 + t ^ 4 - lam * t ^ 2 * t ^ 2 = -((lam - 2) * t ^ 4) := by ring
    rw [e]
    linarith
