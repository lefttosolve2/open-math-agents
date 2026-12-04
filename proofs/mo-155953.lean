import OMAStatements.S_mo_155953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  refine ⟨?_, ?_⟩
  · intro m
    rw [Nat.find_eq_iff]
    exact ⟨Nat.lt_succ_self m, fun k hk => by omega⟩
  · have h : (fun m : ℕ => (((m+1 : ℕ) : ℝ) - m) / Real.sqrt m)
        = fun m : ℕ => (Real.sqrt m)⁻¹ := by
      funext m
      push_cast
      rw [add_sub_cancel_left, one_div]
    rw [h]
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
