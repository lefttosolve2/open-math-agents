import OMAStatements.S_mse_186042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_186042.main := by
  have hs : ∀ x : ℝ, 0 < Real.sqrt (x ^ 2 + 1) := fun x => Real.sqrt_pos.mpr (by positivity)
  have hsq : ∀ x : ℝ, Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := fun x => Real.sq_sqrt (by positivity)
  have hlt : ∀ x : ℝ, |x| < Real.sqrt (x ^ 2 + 1) := fun x => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  refine ⟨fun x _ => ?_, fun x _ y _ hxy => ?_, fun y hy => ?_⟩
  · show -1 < x / Real.sqrt (x ^ 2 + 1) ∧ x / Real.sqrt (x ^ 2 + 1) < 1
    have h := hlt x
    have h0 := hs x
    rw [lt_div_iff₀ h0, div_lt_iff₀ h0]
    exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  · have hx := hs x
    have hy := hs y
    have h1 : x * Real.sqrt (y ^ 2 + 1) = y * Real.sqrt (x ^ 2 + 1) := (div_eq_div_iff hx.ne' hy.ne').mp hxy
    have h2 : x ^ 2 * (y ^ 2 + 1) = y ^ 2 * (x ^ 2 + 1) := by
      have h3 := congrArg (fun t => t ^ 2) h1
      simp only [mul_pow, hsq] at h3
      exact h3
    have h3 : x ^ 2 = y ^ 2 := by linear_combination h2
    have h4 : Real.sqrt (y ^ 2 + 1) = Real.sqrt (x ^ 2 + 1) := by rw [h3]
    rw [h4] at h1
    have h5 : (x - y) * Real.sqrt (x ^ 2 + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h5 with h | h
    · linarith
    · exact absurd h hx.ne'
  · obtain ⟨h1, h2⟩ := hy
    have hp : 0 < 1 - y ^ 2 := by nlinarith
    have hp' := hp.ne'
    have hq := Real.sqrt_pos.mpr hp
    have hq' := hq.ne'
    have hq2 : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hp.le
    refine ⟨y / Real.sqrt (1 - y ^ 2), Set.mem_univ _, ?_⟩
    show y / Real.sqrt (1 - y ^ 2) / Real.sqrt ((y / Real.sqrt (1 - y ^ 2)) ^ 2 + 1) = y
    have e : (y / Real.sqrt (1 - y ^ 2)) ^ 2 + 1 = (1 / Real.sqrt (1 - y ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, hq2]
      first | (field_simp; done) | (field_simp; ring)
    rw [e, Real.sqrt_sq (by positivity)]
    first | (field_simp; done) | (field_simp; ring)
