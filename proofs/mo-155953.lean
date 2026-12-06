import OMAStatements.S_mo_155953
import Mathlib

/-!
The least n with m < n is m + 1 (Nat.find_eq_iff). The numerator of the quotient is
(m + 1) - m = 1, so the function is 1 / sqrt m, which tends to 0 since sqrt m tends to
infinity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  refine ⟨fun m => ?_, ?_⟩
  · rw [Nat.find_eq_iff]
    exact ⟨Nat.lt_succ_self m, fun n hn h => by omega⟩
  · have e : (fun m : ℕ => (((m + 1 : ℕ) : ℝ) - m) / Real.sqrt m) =
        fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹ := by
      funext m
      push_cast
      ring
    rw [e]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
