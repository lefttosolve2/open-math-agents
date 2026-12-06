import OMAStatements.S_mse_1539428
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1539428.main := by
  intro f f' hc hd h0 hle x hx
  have hmono : MonotoneOn (fun y => Real.exp (-y) * f y) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun y => -Real.exp (-y) * f y + Real.exp (-y) * f' y) (convex_Ici 0)
    · exact ContinuousOn.mul (by fun_prop) hc
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : 0 < y := hy
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-y)) y := by
        simpa using (hasDerivAt_neg y).exp
      exact (h1.mul (hd y hy')).hasDerivWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : 0 < y := hy
      have h2 := hle y hy'
      have he := Real.exp_pos (-y)
      nlinarith
  have h1 := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx.le) hx.le
  simp only [neg_zero, Real.exp_zero, one_mul, h0] at h1
  have e : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  rw [mul_one, ← mul_assoc, e, one_mul] at h3
  linarith [hle x hx]
