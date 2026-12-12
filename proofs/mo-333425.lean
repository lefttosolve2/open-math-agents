-- Upstream: statements/mo-333425.lean (declaration OMA.S_mo_333425.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_333425
import Mathlib

open OMA.S_mo_333425

theorem OMA.solution : type_of% @OMA.S_mo_333425.main := by
  refine ⟨fun p => by simp [flow], fun p t ht h => ?_⟩
  simp only [flow, Prod.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : ((t : ℝ) : AngleCircle) = 0 := by simpa using h1
  have e2 : ((Real.sqrt 2 * t : ℝ) : AngleCircle) = 0 := by simpa using h2
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 e1
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 e2
  simp only [zsmul_eq_mul, mul_one] at hn hm
  exact irrational_sqrt_two ⟨(m : ℚ) / n, by
    push_cast
    rw [hm, hn, mul_div_assoc, div_self ht.ne', mul_one]⟩
