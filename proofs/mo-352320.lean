import OMAStatements.S_mo_352320
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  simp only [OMA.S_mo_352320.fiber]
  refine ⟨by simp, fun s hs => ?_⟩
  rw [Ideal.eq_top_iff_one]
  have h : C s ∈ (Ideal.span {X, X + C s} : Ideal ℚ[X]) := by
    have := Ideal.sub_mem _ (Ideal.subset_span (by simp : X + C s ∈ ({X, X + C s} : Set ℚ[X]))) (Ideal.subset_span (by simp : X ∈ ({X, X + C s} : Set ℚ[X])))
    simpa using this
  have := Ideal.mul_mem_left _ (C s⁻¹) h
  rwa [← C_mul, inv_mul_cancel₀ hs, C_1] at this
