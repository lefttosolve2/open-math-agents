import OMAStatements.S_arxiv_2410_02020
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_02020.main := by
  intro J hJ
  have hJr : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) < (J : ℝ) := by linarith
  have hJne : (J : ℝ) ≠ 0 := hJ0.ne'
  have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
  have hs : 0 < Real.sqrt (J : ℝ) := Real.sqrt_pos.mpr hJ0
  have hss : Real.sqrt (J : ℝ) * Real.sqrt (J : ℝ) = J := Real.mul_self_sqrt hJ0.le
  set A : ℝ := ((J : ℝ) + 1) / Real.sqrt J with hA
  set p : ℝ := (J : ℝ) / (J + 1) with hp
  have hApos : 0 < A := by positivity
  have hAA : A * A = ((J : ℝ) + 1) ^ 2 / J := by
    rw [hA, div_mul_div_comm, hss]; ring
  refine ⟨fun t => p * A * (A * t) ^ (p - 1), fun t ht => ?_⟩
  have hAt : 0 < A * t := mul_pos hApos ht
  have h1 : HasDerivAt (fun t : ℝ => A * t) A t := by
    simpa using (hasDerivAt_id t).const_mul A
  refine ⟨?_, ?_, ?_⟩
  · have h0 := h1.rpow_const (p := p) (Or.inl hAt.ne')
    convert h0 using 1
    ring
  · have h2 := (h1.rpow_const (p := p - 1) (Or.inl hAt.ne')).const_mul (p * A)
    have e1 : ((A * t) ^ p) ^ (-((J : ℝ) + 2) / J) = (A * t) ^ (p - 1 - 1) := by
      rw [← Real.rpow_mul hAt.le]
      congr 1
      rw [hp]; field_simp; ring
    have e2 : p * (p - 1) * (A * A) = -1 := by
      rw [hAA, hp]; field_simp; ring
    have e5 : -((A * t) ^ p) ^ (-((J : ℝ) + 2) / J)
        = p * A * (A * (p - 1) * (A * t) ^ (p - 1 - 1)) := by
      rw [e1]
      have e6 : p * A * (A * (p - 1) * (A * t) ^ (p - 1 - 1))
          = (p * (p - 1) * (A * A)) * (A * t) ^ (p - 1 - 1) := by ring
      rw [e6, e2]; ring
    rw [e5]
    exact h2
  · have e3 : ((A * t) ^ p) ^ (-2 / (J : ℝ)) = ((A * t) ^ (p - 1)) ^ 2 := by
      rw [← Real.rpow_mul hAt.le, ← Real.rpow_natCast, ← Real.rpow_mul hAt.le]
      congr 1
      rw [hp]; push_cast; field_simp; ring
    have e4 : (p * A) ^ 2 = J := by
      have e7 : (p * A) ^ 2 = p ^ 2 * (A * A) := by ring
      rw [e7, hAA, hp]; field_simp
    show (p * A * (A * t) ^ (p - 1)) ^ 2 = _
    rw [e3, mul_pow, e4]
