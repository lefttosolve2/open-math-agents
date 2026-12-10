import OMAStatements.S_mo_333425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333425.main := by
  refine ⟨fun p => ?_, fun p t ht h => ?_⟩
  · simp [OMA.S_mo_333425.flow, AddCircle.coe_period]
  · simp only [OMA.S_mo_333425.flow, Prod.ext_iff, add_eq_left] at h
    obtain ⟨h1, h2⟩ := h
    rw [AddCircle.coe_eq_zero_iff] at h1 h2
    obtain ⟨n, hn⟩ := h1
    obtain ⟨m, hm⟩ := h2
    simp only [zsmul_eq_mul, mul_one] at hn hm
    have hn0 : (n:ℝ) ≠ 0 := by rw [hn]; exact ht.ne'
    have : Real.sqrt 2 = (m:ℝ) / n := by rw [eq_div_iff hn0, hn]; linarith
    exact irrational_sqrt_two ⟨(m:ℚ)/n, by push_cast; rw [this]⟩
