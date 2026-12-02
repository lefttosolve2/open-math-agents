import OMAStatements.S_mo_355340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355340.main := by
  intro n A
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero, not_not,
    LinearMap.ker_eq_bot, ← Matrix.isUnit_toLin'_iff]
  exact ⟨fun h => (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr h),
    fun h => LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp h)⟩
