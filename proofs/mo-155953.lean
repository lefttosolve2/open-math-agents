import OMAStatements.S_mo_155953
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  refine ⟨fun m => ?_, ?_⟩
  · rw [Nat.find_eq_iff]
    refine ⟨Nat.lt_succ_self m, fun n hn h => ?_⟩
    omega
  · have e : (fun m : ℕ => (((m+1 : ℕ) : ℝ) - m) / Real.sqrt m) = fun m : ℕ => 1 / Real.sqrt m := by
      funext m
      push_cast
      ring
    rw [e]
    have h1 : Filter.Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simp only [one_div]
    exact h1.inv_tendsto_atTop

